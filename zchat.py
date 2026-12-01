#!/usr/bin/env python3
"""
ZChat — мини-замена Discord поверх ZeroTier (без серверов и белого IP).

Что делает приложение само:
  * Windows: если ZeroTier One не установлен — скачивает официальный установщик
    и ставит его тихо (нужно ОДНО подтверждение UAC), открывает порт в брандмауэре
    и получает доступ к локальному API ZeroTier.
  * Вход в сеть по коду (Network ID) прямо в окне приложения.
  * Код сети, ник, IP хоста и порт запоминаются в zchat_data/config.json
    (создаётся автоматически). При следующем запуске подключение идёт само.
  * Текстовый чат (TCP) и голосовые звонки (UDP) через комнату, которую создаёт один из участников.
  * Выбор устройств ввода/вывода, громкость микрофона, общая громкость звука
    и громкость каждого участника отдельно (всё запоминается).
  * Отправка фотографий (файл или картинка из буфера обмена): превью в чате,
    клик по превью — открыть крупно / сохранить. Принятые фото лежат в zchat_data/received.
  * Автопоиск комнат («лобби») в вашей сети ZeroTier, пинг до каждой комнаты,
    кнопка «Проверить связь» с понятным диагнозом и живой пинг во время сессии.

Нужные pip-пакеты:  numpy sounddevice  (голос)  и  pillow  (фото любых форматов;
без него отправляются только PNG и GIF). Приложение предложит поставить их само.
Linux/macOS: ZeroTier One нужно поставить вручную (приложение подскажет команды).
"""
import base64
import collections
import io
import ipaddress
import json
import math
import os
import queue
import re
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
import traceback
import urllib.error
import urllib.request
from pathlib import Path

import tkinter as tk
from tkinter import ttk, scrolledtext, messagebox, filedialog, simpledialog

try:
    import numpy as np
    import sounddevice as sd
    AUDIO_OK = True
except Exception:  # нет пакетов или PortAudio
    np = sd = None
    AUDIO_OK = False

try:
    from PIL import Image, ImageGrab, ImageOps, ImageTk
    PIL_OK = True
except Exception:  # Pillow не установлен
    Image = ImageGrab = ImageOps = ImageTk = None
    PIL_OK = False

DEFAULT_PORT = 9987
LOBBY_Q = b"ZCHATQ"      # UDP-запрос «есть тут комната?»
LOBBY_R = b"ZCHATR"      # UDP-ответ комнаты: LOBBY_R + номер раунда + JSON
APP_NAME = "ZChat"
IS_WIN = os.name == "nt"

DEFAULT_DEV = "По умолчанию (системное)"
MAX_IMG_BYTES = 6 * 1024 * 1024            # максимум на одно фото после сжатия
MAX_IMG_B64 = MAX_IMG_BYTES * 4 // 3 + 64  # то же в base64 (проверка на сервере)
IMG_MAX_SIDE = 1920                        # большие фото уменьшаются до этого размера
IMG_SMALL = 400 * 1024                     # маленькие PNG/JPEG/GIF уходят без перекодирования
IMG_EXT = (".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp")


# ───────────────────────── Папка данных и конфиг ─────────────────────────
def data_dir() -> Path:
    base = Path(sys.executable).parent if getattr(sys, "frozen", False) \
        else Path(__file__).resolve().parent
    for d in (base / "zchat_data", Path.home() / ".zchat"):
        try:
            d.mkdir(parents=True, exist_ok=True)
            probe = d / ".w"
            probe.write_text("ok")
            probe.unlink()
            return d
        except OSError:
            continue
    raise RuntimeError("Нет доступной для записи папки для данных")


class Config:
    """Настройки в zchat_data/config.json (файл создаётся автоматически)."""

    def __init__(self, folder: Path):
        self.path = folder / "config.json"
        try:
            self.data = json.loads(self.path.read_text(encoding="utf-8"))
        except Exception:
            self.data = {}

    def get(self, key, default=""):
        return self.data.get(key, default)

    def update(self, **kw):
        self.data.update(kw)
        try:
            tmp = self.path.with_suffix(".tmp")
            tmp.write_text(json.dumps(self.data, ensure_ascii=False, indent=2), encoding="utf-8")
            tmp.replace(self.path)
        except OSError:
            pass


# ───────────────────────── Изображения ─────────────────────────
def safe_name(s) -> str:
    s = re.sub(r"[^\w.\- ]", "_", os.path.basename(str(s)))[:80].strip()
    return s or "image"


def sniff_image(raw: bytes):
    """Определяет формат по первым байтам (расширению файла не доверяем)."""
    if raw[:8] == b"\x89PNG\r\n\x1a\n":
        return "png"
    if raw[:3] == b"\xff\xd8\xff":
        return "jpg"
    if raw[:6] in (b"GIF87a", b"GIF89a"):
        return "gif"
    if raw[:4] == b"RIFF" and raw[8:12] == b"WEBP":
        return "webp"
    if raw[:2] == b"BM":
        return "bmp"
    return None


def prepare_pil(im, stem):
    """Уменьшает и сжимает PIL-изображение так, чтобы влезло в MAX_IMG_BYTES."""
    im = ImageOps.exif_transpose(im)
    im.thumbnail((IMG_MAX_SIDE, IMG_MAX_SIDE))
    alpha = im.mode in ("RGBA", "LA", "PA") or "transparency" in im.info
    if alpha:
        im, fmt, ext = im.convert("RGBA"), "PNG", ".png"
    else:
        im, fmt, ext = im.convert("RGB"), "JPEG", ".jpg"
    stem = safe_name(stem)
    for scale in (1.0, 0.7, 0.5, 0.35):
        cur = im if scale == 1.0 else im.resize(
            (max(1, int(im.width * scale)), max(1, int(im.height * scale))))
        buf = io.BytesIO()
        if fmt == "JPEG":
            cur.save(buf, "JPEG", quality=85, optimize=True)
        else:
            cur.save(buf, "PNG", optimize=True)
        if buf.tell() <= MAX_IMG_BYTES:
            return buf.getvalue(), stem + ext
    raise ValueError(f"{stem}: изображение слишком большое")


def prepare_image(path):
    """Читает файл и возвращает (байты, имя) для отправки. Бросает ValueError с понятным текстом."""
    p = Path(path)
    raw = p.read_bytes()
    kind = sniff_image(raw)
    if kind is None:
        raise ValueError(f"{p.name}: это не изображение")
    if PIL_OK:
        if kind in ("png", "jpg", "gif") and len(raw) <= IMG_SMALL:
            return raw, safe_name(p.name)
        try:
            return prepare_pil(Image.open(io.BytesIO(raw)), p.stem)
        except ValueError:
            raise
        except Exception as e:
            raise ValueError(f"{p.name}: не удалось обработать ({e})")
    if kind not in ("png", "gif"):
        raise ValueError(f"{p.name}: без Pillow можно отправлять только PNG и GIF "
                         "(установите: pip install pillow)")
    if len(raw) > MAX_IMG_BYTES:
        raise ValueError(f"{p.name}: файл больше {MAX_IMG_BYTES // 1024 // 1024} МБ")
    return raw, safe_name(p.name)


def make_photo(raw: bytes, max_side: int):
    """tk.PhotoImage, уменьшенный до max_side (увеличивать не будем). None — если не удалось."""
    try:
        if PIL_OK:
            im = Image.open(io.BytesIO(raw))
            im = ImageOps.exif_transpose(im)
            im.thumbnail((max_side, max_side))
            if im.mode not in ("RGB", "RGBA"):
                im = im.convert("RGBA")
            return ImageTk.PhotoImage(im)
        ph = tk.PhotoImage(data=base64.b64encode(raw))
        k = max(1, math.ceil(max(ph.width(), ph.height()) / max_side))
        return ph.subsample(k) if k > 1 else ph
    except Exception:
        return None


# ───────────────────────── ZeroTier: установка и управление ─────────────────────────
WIN_SETUP_PS1 = r"""
$ErrorActionPreference = 'Continue'
$msi = '@@MSI@@'
if ($msi -ne '' -and (Test-Path -LiteralPath $msi)) {
    Start-Process -FilePath msiexec.exe -ArgumentList ('/i "' + $msi + '" /qn /norestart') -Wait
}
$tok = Join-Path $env:ProgramData 'ZeroTier\One\authtoken.secret'
for ($i = 0; $i -lt 90 -and -not (Test-Path -LiteralPath $tok); $i++) { Start-Sleep -Seconds 1 }
if (Test-Path -LiteralPath $tok) { Copy-Item -LiteralPath $tok -Destination '@@DEST@@' -Force }
foreach ($n in 'ZChat TCP','ZChat UDP') { netsh advfirewall firewall delete rule name="$n" | Out-Null }
netsh advfirewall firewall add rule name="ZChat TCP" dir=in action=allow protocol=TCP localport=@@PORT@@ profile=any | Out-Null
netsh advfirewall firewall add rule name="ZChat UDP" dir=in action=allow protocol=UDP localport=@@PORT@@ profile=any | Out-Null
"""


class ZeroTierLocal:
    """Управление системным ZeroTier One через его локальный HTTP API."""
    MSI_URL = "https://download.zerotier.com/dist/ZeroTierOne.msi"
    WIN_EXE = [r"C:\Program Files (x86)\ZeroTier\One\zerotier-one_x64.exe",
               r"C:\Program Files\ZeroTier\One\zerotier-one_x64.exe"]

    def __init__(self, folder: Path, api="http://127.0.0.1:9993"):
        self.folder = folder
        self.own_token = folder / "ztauth.secret"
        self.api_url = api
        self.node_id = ""
        self.ip = ""
        self.cidr = ""
        self.state = "idle"
        self.busy = False

    # --- токен и API
    def _token(self):
        cands = [self.own_token, Path.home() / ".zeroTierOneAuthToken"]
        if IS_WIN:
            cands.append(Path(os.environ.get("ProgramData", r"C:\ProgramData"))
                         / "ZeroTier" / "One" / "authtoken.secret")
        elif sys.platform == "darwin":
            cands.append(Path("/Library/Application Support/ZeroTier/One/authtoken.secret"))
        else:
            cands.append(Path("/var/lib/zerotier-one/authtoken.secret"))
        for p in cands:
            try:
                t = p.read_text().strip()
                if t:
                    return t
            except OSError:
                continue
        return None

    def api(self, method, path, body=None, timeout=5):
        token = self._token()
        if not token:
            raise PermissionError("нет доступа к токену ZeroTier")
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(self.api_url + path, data=data, method=method,
                                     headers={"X-ZT1-Auth": token})
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read().decode() or "null"
        return json.loads(raw)

    def diagnose(self):
        """ready — API доступен; noaccess — ZeroTier есть, но нет токена; missing — не установлен."""
        try:
            self.api("GET", "/status", timeout=3)
            return "ready"
        except urllib.error.HTTPError:
            return "noaccess"
        except Exception:
            pass
        if IS_WIN:
            return "noaccess" if any(os.path.exists(p) for p in self.WIN_EXE) else "missing"
        for p in ("/var/lib/zerotier-one", "/Library/Application Support/ZeroTier"):
            if os.path.isdir(p):
                return "noaccess"
        return "missing"

    # --- Windows: установка и настройка
    def setup_windows(self, install, port, cb):
        msi = ""
        if install:
            msi = os.path.join(tempfile.gettempdir(), "ZeroTierOne.msi")
            last = [-1]

            def hook(blocks, bsize, total):
                if total > 0:
                    pct = min(100, int(blocks * bsize * 100 / total))
                    if pct != last[0] and pct % 5 == 0:
                        last[0] = pct
                        cb("starting", f"Скачиваю ZeroTier One… {pct}%")
            cb("starting", "Скачиваю ZeroTier One…")
            urllib.request.urlretrieve(self.MSI_URL, msi, hook)
        cb("starting", "Установка и настройка — подтвердите окно Windows (UAC)…")
        q = lambda s: str(s).replace("'", "''")
        script = (WIN_SETUP_PS1.replace("@@MSI@@", q(msi))
                  .replace("@@DEST@@", q(self.own_token)).replace("@@PORT@@", str(int(port))))
        ps1 = Path(tempfile.gettempdir()) / "zchat_setup.ps1"
        ps1.write_text(script, encoding="utf-8-sig")
        launch = ("Start-Process powershell -Verb RunAs -Wait -WindowStyle Hidden "
                  "-ArgumentList '-NoProfile -ExecutionPolicy Bypass -File \"" + q(ps1) + "\"'")
        subprocess.run(["powershell", "-NoProfile", "-Command", launch],
                       creationflags=subprocess.CREATE_NO_WINDOW, timeout=900)
        for _ in range(60):
            if self.diagnose() == "ready":
                return
            cb("starting", "Жду запуска службы ZeroTier…")
            time.sleep(1.5)
        raise RuntimeError("не удалось получить доступ к ZeroTier "
                           "(возможно, вы отклонили запрос UAC) — нажмите «Подключиться» ещё раз")

    # --- вход в сеть
    def connect(self, nwid, cb, setup=None, port=DEFAULT_PORT):
        if self.busy:
            return
        self.busy = True
        threading.Thread(target=self._run, args=(nwid, cb, setup, port), daemon=True).start()

    def _run(self, nwid, cb, setup, port):
        try:
            self.state = "starting"
            if setup and IS_WIN:
                self.setup_windows(setup == "install", port, cb)
            cb("starting", "Подключаюсь к службе ZeroTier…")
            self.node_id = str(self.api("GET", "/status").get("address", ""))
            self.state = "joining"
            cb("joining", "Вхожу в сеть…")
            self.api("POST", f"/network/{nwid}", {})
            shown = None
            while True:
                st = self.api("GET", f"/network/{nwid}")
                status = st.get("status", "")
                v4 = [a for a in st.get("assignedAddresses", []) if ":" not in a]
                ips = [a.split("/")[0] for a in v4]
                if status == "OK" and ips:
                    self.ip = ips[0]
                    self.cidr = v4[0] if "/" in v4[0] else ips[0] + "/24"
                    self.state = "ready"
                    cb("ready", f"Готово. Ваш ZeroTier-IP: {self.ip}")
                    return
                if status == "NOT_FOUND":
                    raise RuntimeError("сеть с таким кодом не найдена — проверьте Network ID")
                if status == "ACCESS_DENIED":
                    msg = (f"Ожидание авторизации. Откройте my.zerotier.com → ваша сеть → Members "
                           f"и поставьте галочку Auth у узла {self.node_id}")
                else:
                    msg = f"Получаю настройки сети… ({status or '…'})"
                if msg != shown:
                    shown = msg
                    cb("joining", msg)
                time.sleep(1.5)
        except Exception as e:
            self.state = "error"
            cb("error", f"Ошибка ZeroTier: {e}")
        finally:
            self.busy = False


def manual_install_help():
    if sys.platform == "darwin":
        tok = "/Library/Application Support/ZeroTier/One/authtoken.secret"
        return ("Установите ZeroTier One с https://www.zerotier.com/download/ , затем выполните "
                "в терминале:\n\nsudo cp \"" + tok + "\" ~/.zeroTierOneAuthToken && "
                "sudo chown $USER ~/.zeroTierOneAuthToken")
    return ("Установите ZeroTier One:\n\ncurl -s https://install.zerotier.com | sudo bash\n\n"
            "Затем дайте приложению доступ к токену:\n\n"
            "sudo cp /var/lib/zerotier-one/authtoken.secret ~/.zeroTierOneAuthToken && "
            "sudo chown $USER ~/.zeroTierOneAuthToken\n\nПосле этого нажмите «Подключиться».")


# ───────────────────────── Сеть: брандмауэр, пинг, поиск комнат ─────────────────────────
def udp_noreset(s):
    """Windows: ICMP «порт недоступен» не должен ломать recvfrom() на UDP-сокете (WinError 10054)."""
    if IS_WIN:
        try:
            s.ioctl(socket.SIO_UDP_CONNRESET, False)
        except Exception:
            pass


def firewall_rules_ok(port):
    """Windows: есть ли правила брандмауэра ZChat для этого порта (проверка прав не требует)."""
    if not IS_WIN:
        return True
    for proto in ("TCP", "UDP"):
        try:
            r = subprocess.run(["netsh", "advfirewall", "firewall", "show", "rule",
                                f"name=ZChat-{proto}-{int(port)}"], capture_output=True,
                               timeout=10, creationflags=subprocess.CREATE_NO_WINDOW)
        except Exception:
            return True          # не смогли проверить — не мешаем
        if r.returncode != 0:
            return False
    return True


def open_firewall(port):
    """Windows: добавляет входящие правила TCP+UDP для порта (одно окно UAC)."""
    port = int(port)
    cmd = " & ".join(f"netsh advfirewall firewall add rule name=ZChat-{p}-{port} dir=in "
                     f"action=allow protocol={p} localport={port} profile=any"
                     for p in ("TCP", "UDP"))
    launch = ("Start-Process cmd -Verb RunAs -Wait -WindowStyle Hidden "
              f"-ArgumentList '/c {cmd}'")
    subprocess.run(["powershell", "-NoProfile", "-Command", launch], timeout=300,
                   creationflags=subprocess.CREATE_NO_WINDOW)
    return firewall_rules_ok(port)


def ping_icmp(host, count=3, wait_ms=1500):
    """Системный ping. Возвращает список RTT (мс); пусто — нет ответов или ICMP заблокирован."""
    if IS_WIN:
        cmd = ["ping", "-n", str(count), "-w", str(wait_ms), host]
        kw = {"creationflags": subprocess.CREATE_NO_WINDOW}
    else:
        cmd = ["ping", "-c", str(count), "-W", str(max(1, wait_ms // 1000)), host]
        kw = {}
    try:
        r = subprocess.run(cmd, capture_output=True, timeout=count * (wait_ms / 1000 + 1) + 3, **kw)
    except Exception:
        return []
    res = []
    for line in r.stdout.decode("utf-8", "replace").splitlines():
        if IS_WIN:   # язык Windows не важен: ищем «число…TTL=»
            m = re.search(r"[=<]\s*(\d+)\D{1,8}TTL=", line, re.I)
        else:
            m = re.search(r"time[=<]\s*([\d.]+)", line)
        if m:
            res.append(float(m.group(1)))
    return res


def _parse_room_info(data):
    try:
        return json.loads(data[7:].decode("utf-8"))
    except Exception:
        return {}


def probe_udp(host, port, count=3, timeout=1.0):
    """Шлёт комнате UDP-запрос. Возвращает ([RTT мс], info комнаты или None)."""
    rtts, info = [], None
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    udp_noreset(s)
    s.settimeout(timeout)
    try:
        for i in range(count):
            t0 = time.perf_counter()
            s.sendto(LOBBY_Q + bytes([i]), (host, port))
            while True:
                try:
                    data, _ = s.recvfrom(2048)
                except (socket.timeout, ConnectionResetError):
                    break
                if data[:6] == LOBBY_R and data[6:7] == bytes([i]):
                    rtts.append((time.perf_counter() - t0) * 1000)
                    info = _parse_room_info(data)
                    break
    except OSError:
        pass
    finally:
        s.close()
    return rtts, info


def probe_tcp(host, port, timeout=4.0):
    """('ok'|'refused'|'timeout'|'error', мс или текст ошибки)."""
    t0 = time.perf_counter()
    try:
        socket.create_connection((host, port), timeout=timeout).close()
        return "ok", (time.perf_counter() - t0) * 1000
    except ConnectionRefusedError:
        return "refused", (time.perf_counter() - t0) * 1000
    except socket.timeout:
        return "timeout", None
    except OSError as e:
        return "error", str(e)


def diagnose_host(host, port, quick=False):
    """Проверка связи с хостом: ICMP + UDP + TCP. Возвращает (строки, вывод-диагноз)."""
    host = host.strip()
    if not host or host.startswith("-") or not re.fullmatch(r"[A-Za-z0-9.\-:]+", host):
        return [], "Некорректный адрес хоста."
    n = 2 if quick else 4
    icmp = ping_icmp(host, n, 1000 if quick else 1500)
    udp, info = probe_udp(host, port, 3, 1.0)
    tcp, tval = probe_tcp(host, port, 4.0 if quick else 6.0)
    avg = lambda v: sum(v) / len(v)
    lines = [
        (f"ICMP-пинг: {avg(icmp):.0f} мс ({len(icmp)} из {n})" if icmp else
         "ICMP-пинг: нет ответа (Windows часто блокирует его — это не страшно)"),
        (f"UDP-проба комнаты: {avg(udp):.0f} мс ({len(udp)} из 3)" if udp else
         f"UDP-проба комнаты: нет ответа на порту {port}"),
        {"ok": f"TCP-порт {port}: открыт, {tval:.0f} мс",
         "refused": f"TCP-порт {port}: отказ (на хосте нет комнаты на этом порту)",
         "timeout": f"TCP-порт {port}: нет ответа (блокируется брандмауэром или нет пути)",
         "error": f"TCP-порт {port}: ошибка — {tval}"}[tcp],
    ]
    if tcp == "ok":
        verdict = "Связь в порядке — можно подключаться к комнате."
    elif tcp == "refused":
        verdict = (f"Хост доступен, но на порту {port} нет комнаты. Пусть друг нажмёт "
                   "«Создать комнату» и проверьте, что порт у вас одинаковый.")
    elif icmp or udp:
        verdict = (f"Хост виден в ZeroTier, но TCP-порт {port} закрыт. Хосту нужно нажать "
                   "«Создать комнату» и согласиться на открытие порта в брандмауэре (UAC).")
    else:
        verdict = ("Нет связи с хостом по ZeroTier. Проверьте: у обоих статус «Готово» и "
                   "одинаковый Network ID; оба узла авторизованы (Auth) в my.zerotier.com → "
                   "Members; IP хоста — это адрес ZeroTier (вид 10.x.x.x), а не домашний. "
                   "Подождите ~30 секунд: первое соединение идёт через ретранслятор и "
                   "устанавливается не сразу.")
    return lines, verdict


def scan_lobby(cidr, my_ip, ports, extra_hosts=(), duration=2.4):
    """Автопоиск комнат: UDP-запрос на все адреса подсети ZeroTier (+ broadcast).
    Возвращает список словарей {ip, port, room, host, users, pw, ping}, отсортированный по пингу."""
    try:
        net = ipaddress.ip_interface(cidr).network
    except ValueError:
        net = ipaddress.ip_network(f"{my_ip}/24", strict=False)
    if net.prefixlen < 22:      # огромная сеть — сканируем только свою /22
        net = ipaddress.ip_network(f"{my_ip}/22", strict=False)
    targets = [str(h) for h in net.hosts() if str(h) != my_ip]
    targets += [h for h in extra_hosts if h and h not in targets and h != my_ip]
    targets.append(str(net.broadcast_address))
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    udp_noreset(s)
    try:
        s.bind((my_ip, 0))       # строго через интерфейс ZeroTier
    except OSError:
        s.bind(("", 0))
    s.settimeout(0.1)
    sent, found = {}, {}
    rounds, nxt = 3, 0           # 3 раунда: первые пакеты через ретранслятор могут теряться
    t_start = time.perf_counter()
    try:
        while time.perf_counter() - t_start < duration:
            if nxt < rounds and time.perf_counter() - t_start >= nxt * 0.7:
                pkt = LOBBY_Q + bytes([nxt])
                for port in ports:
                    for ip in targets:
                        sent[(nxt, ip)] = time.perf_counter()
                        try:
                            s.sendto(pkt, (ip, port))
                        except OSError:
                            pass
                nxt += 1
                continue
            try:
                data, addr = s.recvfrom(2048)
            except (socket.timeout, ConnectionResetError):
                continue
            except OSError:
                break
            if len(data) < 7 or data[:6] != LOBBY_R:
                continue
            ip, aport = addr[0], addr[1]
            rtt = (time.perf_counter() - sent.get((data[6], ip), t_start)) * 1000
            info = _parse_room_info(data)
            key = (ip, aport)
            if key not in found or rtt < found[key]["ping"]:
                found[key] = {"ip": ip, "port": int(info.get("port", aport)),
                              "room": str(info.get("room", "Комната"))[:40],
                              "host": str(info.get("host", "?"))[:32],
                              "users": int(info.get("users", 0)),
                              "pw": bool(info.get("pw")), "ping": rtt}
    finally:
        s.close()
    return sorted(found.values(), key=lambda r: r["ping"])


# ───────────────────────── Сервер комнаты (хост) ─────────────────────────
class _Cl:
    def __init__(self, cid, name, sock):
        self.id, self.name, self.sock = cid, name, sock
        self.udp = None
        self.voice = False
        self.slock = threading.Lock()


class Server:
    def __init__(self, port, password="", room=""):
        self.port, self.password, self.room = port, password, room or "Комната"
        self.clients = {}
        self.lock = threading.Lock()
        self.next_id = 1
        self.history = collections.deque(maxlen=50)
        self.running = False

    def start(self):
        self.tcp = socket.socket()
        self.tcp.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.tcp.bind(("0.0.0.0", self.port))
        self.tcp.listen(32)
        self.udp = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.udp.bind(("0.0.0.0", self.port))
        udp_noreset(self.udp)
        self.running = True
        threading.Thread(target=self._accept, daemon=True).start()
        threading.Thread(target=self._udp_loop, daemon=True).start()

    def stop(self):
        self.running = False
        for s in (self.tcp, self.udp):
            try:
                s.close()
            except OSError:
                pass
        with self.lock:
            for c in list(self.clients.values()):
                try:
                    c.sock.close()
                except OSError:
                    pass

    def _accept(self):
        while self.running:
            try:
                conn, _ = self.tcp.accept()
            except OSError:
                break
            threading.Thread(target=self._handle, args=(conn,), daemon=True).start()

    @staticmethod
    def _send(c, obj):
        data = (json.dumps(obj, ensure_ascii=False) + "\n").encode()
        try:
            with c.slock:
                c.sock.sendall(data)
        except OSError:
            pass

    def _broadcast(self, obj, exclude=None):
        with self.lock:
            targets = list(self.clients.values())
        for c in targets:
            if c is not exclude:
                self._send(c, obj)

    def _handle(self, conn):
        c = None
        try:
            conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            conn.settimeout(10)
            f = conn.makefile("r", encoding="utf-8", newline="\n")
            hello = json.loads(f.readline())
            conn.settimeout(None)
            if hello.get("t") != "hello":
                return
            tmp = _Cl(0, "", conn)
            if self.password and hello.get("pw", "") != self.password:
                self._send(tmp, {"t": "error", "text": "Неверный пароль комнаты"})
                return
            name = str(hello.get("name", "user"))[:32] or "user"
            with self.lock:
                cid = self.next_id
                self.next_id = self.next_id % 65535 + 1
                c = _Cl(cid, name, conn)
                self.clients[cid] = c
                users = [{"id": o.id, "name": o.name, "voice": o.voice}
                         for o in self.clients.values()]
            self._send(c, {"t": "welcome", "id": cid, "users": users,
                           "history": list(self.history)})
            self._broadcast({"t": "join", "id": cid, "name": name}, exclude=c)
            for line in f:
                msg = json.loads(line)
                t = msg.get("t")
                if t == "msg":
                    text = str(msg.get("text", ""))[:2000].strip()
                    if text:
                        out = {"t": "msg", "id": cid, "name": c.name, "text": text,
                               "ts": time.strftime("%H:%M")}
                        self.history.append(out)
                        self._broadcast(out)
                elif t == "ping":
                    self._send(c, {"t": "pong", "ts": msg.get("ts")})
                elif t == "img":
                    data = msg.get("data")
                    if not isinstance(data, str) or not data:
                        continue
                    if len(data) > MAX_IMG_B64:
                        self._send(c, {"t": "error", "text": "Фото слишком большое (максимум "
                                       f"{MAX_IMG_BYTES // 1024 // 1024} МБ)"})
                        continue
                    self._broadcast({"t": "img", "id": cid, "name": c.name,
                                     "fname": safe_name(msg.get("fname", "image")),
                                     "data": data, "ts": time.strftime("%H:%M")})
                elif t == "voice":
                    c.voice = bool(msg.get("on"))
                    self._broadcast({"t": "voice", "id": cid, "on": c.voice})
        except Exception:
            pass
        finally:
            if c:
                with self.lock:
                    self.clients.pop(c.id, None)
                self._broadcast({"t": "leave", "id": c.id})
            try:
                conn.close()
            except OSError:
                pass

    def host_name(self):
        with self.lock:
            first = min(self.clients) if self.clients else None
            return self.clients[first].name if first is not None else "?"

    def _udp_loop(self):
        while self.running:
            try:
                data, addr = self.udp.recvfrom(4096)
            except ConnectionResetError:
                continue     # Windows: клиент закрыл UDP-порт — это не повод останавливать голос всем
            except OSError:
                break
            if data[:6] == LOBBY_Q:          # автопоиск/пинг: отвечаем описанием комнаты
                info = {"v": 1, "room": self.room, "host": self.host_name(), "port": self.port,
                        "users": len(self.clients), "pw": bool(self.password)}
                try:
                    self.udp.sendto(LOBBY_R + data[6:7]
                                    + json.dumps(info, ensure_ascii=False).encode("utf-8"), addr)
                except OSError:
                    pass
                continue
            if len(data) < 3:
                continue
            typ, cid = struct.unpack(">BH", data[:3])
            c = self.clients.get(cid)
            if not c:
                continue
            c.udp = addr  # запоминаем UDP-адрес отправителя (в т.ч. по keepalive)
            if typ == 1 and c.voice:
                for o in list(self.clients.values()):
                    if o is not c and o.voice and o.udp:
                        try:
                            self.udp.sendto(data, o.udp)
                        except OSError:
                            pass


# ───────────────────────── Клиент ─────────────────────────
class NetClient:
    def __init__(self, on_event):
        self.on_event = on_event
        self.sock = None
        self.slock = threading.Lock()
        self.closing = False

    def connect(self, host, port, name, pw):
        s = socket.create_connection((host, port), timeout=12)
        s.settimeout(None)
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.sock = s
        self.send({"t": "hello", "name": name, "pw": pw})
        threading.Thread(target=self._reader, daemon=True).start()

    def send(self, obj):
        data = (json.dumps(obj, ensure_ascii=False) + "\n").encode()
        try:
            with self.slock:
                self.sock.sendall(data)
        except OSError:
            pass

    def _reader(self):
        try:
            f = self.sock.makefile("r", encoding="utf-8", newline="\n")
            for line in f:
                self.on_event(json.loads(line))
        except Exception:
            pass
        if not self.closing:
            self.on_event({"t": "disconnected"})

    def close(self):
        self.closing = True
        try:
            self.sock.close()
        except Exception:
            pass


# ───────────────────────── Голос ─────────────────────────
_MU = 255.0


def mulaw_encode(pcm: bytes) -> bytes:
    x = np.frombuffer(pcm, dtype=np.int16).astype(np.float32) / 32768.0
    y = np.sign(x) * np.log1p(_MU * np.abs(x)) / np.log1p(_MU)
    return ((y + 1.0) * 127.5 + 0.5).astype(np.uint8).tobytes()


def mulaw_decode(b: bytes) -> bytes:
    y = np.frombuffer(b, dtype=np.uint8).astype(np.float32) / 127.5 - 1.0
    x = np.sign(y) * ((1.0 + _MU) ** np.abs(y) - 1.0) / _MU
    return (np.clip(x, -1.0, 1.0) * 32767.0).astype(np.int16).tobytes()


def list_audio_devices(kind):
    """kind: 'in' (микрофоны) или 'out' (динамики). Возвращает [(индекс, подпись)]."""
    if not AUDIO_OK:
        return []
    key = "max_input_channels" if kind == "in" else "max_output_channels"
    try:
        devs, apis = sd.query_devices(), sd.query_hostapis()
    except Exception:
        return []
    rows = []
    for i, d in enumerate(devs):
        if d[key] > 0:
            rows.append((i, d["name"], apis[d["hostapi"]]["name"]))
    if IS_WIN:  # MME сам приводит частоту дискретизации — самый совместимый вариант
        mme = [r for r in rows if "MME" in r[2]]
        rows = mme or rows
    rows = [r for r in rows
            if "sound mapper" not in r[1].lower() and "primary sound" not in r[1].lower()]
    counts = collections.Counter(r[1] for r in rows)
    return [(i, name if counts[name] == 1 else f"{name} ({api}, #{i})") for i, name, api in rows]


def find_device(kind, label):
    """Индекс устройства по сохранённой подписи; None — устройство по умолчанию."""
    if not label:
        return None
    for i, lab in list_audio_devices(kind):
        if lab == label:
            return i
    return None


class Voice:
    RATE = 16000
    FRAME = 320          # 20 мс; в пакете µ-law: 320 байт
    THRESHOLD = 200      # порог активации микрофона (RMS)
    HANGOVER = 15
    PRIME = 3            # буфер джиттера (кадров)

    def __init__(self, my_id, host, port, in_dev=None, out_dev=None,
                 in_gain=1.0, out_gain=1.0, user_gain=None):
        self.my_id = my_id
        self.addr = (host, port)
        self.in_dev, self.out_dev = in_dev, out_dev
        self.in_gain, self.out_gain = in_gain, out_gain       # 0.0 … 2.0
        self.user_gain = user_gain or (lambda sid: 1.0)      # громкость отдельного участника
        self.muted = False
        self.deafened = False
        self.speaking = False
        self.level = 0.0                                      # уровень микрофона для индикатора
        self.hang = 0
        self.buffers = {}
        self.primed = set()
        self.last_heard = {}
        self.lock = threading.Lock()
        self.running = False
        self.inp = self.out = None

    def _open_streams(self):
        try:
            self.inp = sd.RawInputStream(samplerate=self.RATE, channels=1, dtype="int16",
                                         blocksize=self.FRAME, device=self.in_dev,
                                         callback=self._in)
            self.out = sd.OutputStream(samplerate=self.RATE, channels=1, dtype="int16",
                                       blocksize=self.FRAME, device=self.out_dev,
                                       callback=self._out)
            self.inp.start()
            self.out.start()
        except Exception:
            self._close_streams()
            raise

    def _close_streams(self):
        for s in (self.inp, self.out):
            try:
                s.stop()
                s.close()
            except Exception:
                pass
        self.inp = self.out = None

    def start(self):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.bind(("0.0.0.0", 0))
        udp_noreset(self.sock)
        self.sock.settimeout(0.5)
        try:
            self._open_streams()
        except Exception:
            self.sock.close()
            raise
        self.running = True
        threading.Thread(target=self._recv, daemon=True).start()
        threading.Thread(target=self._keepalive, daemon=True).start()

    def set_devices(self, in_dev, out_dev):
        """Горячая смена устройств во время звонка. При ошибке возвращает прежние и бросает исключение."""
        old = (self.in_dev, self.out_dev)
        self._close_streams()
        self.in_dev, self.out_dev = in_dev, out_dev
        try:
            self._open_streams()
        except Exception:
            self.in_dev, self.out_dev = old
            try:
                self._open_streams()
            except Exception:
                pass
            raise

    def stop(self):
        self.running = False
        self._close_streams()
        try:
            self.sock.close()
        except Exception:
            pass

    def _keepalive(self):
        pkt = struct.pack(">BH", 0, self.my_id)
        while self.running:
            try:
                self.sock.sendto(pkt, self.addr)
            except OSError:
                pass
            time.sleep(1)

    def _in(self, indata, frames, time_info, status):
        x = np.frombuffer(bytes(indata), dtype=np.int16).astype(np.float32)
        g = self.in_gain
        if g != 1.0:
            x = np.clip(x * g, -32768, 32767)
        rms = float(np.sqrt(np.mean(x * x))) if len(x) else 0.0
        self.level = max(rms, self.level * 0.85)
        if rms > self.THRESHOLD:
            self.hang = self.HANGOVER
        if self.hang > 0 and not self.muted:
            self.hang -= 1
            self.speaking = True
            try:
                self.sock.sendto(struct.pack(">BH", 1, self.my_id)
                                 + mulaw_encode(x.astype(np.int16).tobytes()), self.addr)
            except OSError:
                pass
        else:
            self.speaking = False

    def _recv(self):
        while self.running:
            try:
                data, _ = self.sock.recvfrom(4096)
            except (socket.timeout, ConnectionResetError):
                continue
            except OSError:
                break
            if len(data) != 3 + self.FRAME or data[0] != 1:
                continue
            sid = struct.unpack(">H", data[1:3])[0]
            pcm = mulaw_decode(data[3:])
            with self.lock:
                self.buffers.setdefault(sid, collections.deque(maxlen=12)).append(pcm)
                self.last_heard[sid] = time.time()

    def _out(self, outdata, frames, time_info, status):
        mix = np.zeros(self.FRAME, dtype=np.float32)
        with self.lock:
            for sid, dq in self.buffers.items():
                if sid not in self.primed:
                    if len(dq) >= self.PRIME:
                        self.primed.add(sid)
                    else:
                        continue
                if dq:
                    frame = np.frombuffer(dq.popleft(), dtype=np.int16).astype(np.float32)
                    try:
                        frame *= float(self.user_gain(sid))
                    except Exception:
                        pass
                    mix += frame
                else:
                    self.primed.discard(sid)
        if self.deafened:
            mix[:] = 0
        mix *= self.out_gain
        mix = np.clip(mix, -32768, 32767).astype(np.int16)
        outdata[:] = 0
        n = min(frames, len(mix))
        outdata[:n, 0] = mix[:n]

    def is_speaking(self, sid):
        return time.time() - self.last_heard.get(sid, 0) < 0.4


# ───────────────────────── Интерфейс ─────────────────────────
class App:
    def __init__(self, root):
        self.root = root
        root.title("ZChat — голос и чат через ZeroTier")
        root.geometry("940x860")
        self.folder = data_dir()
        self.cfg = Config(self.folder)
        self.zt = ZeroTierLocal(self.folder)
        self.ui_q = queue.Queue()
        self.client = None
        self.server = None
        self.voice = None
        self.my_id = None
        self.users = {}
        self.conn_host = None
        self.conn_port = DEFAULT_PORT
        self._last_users_view = None
        self._last_sig = None
        self._row_uids = []
        self.sel_uid = None
        self._uvol_lock = False
        self.audio_win = None
        self._devs = {"in": [], "out": []}
        self.img_refs = []
        self.lobby_rooms = {}
        self._lobby_prog = False
        self.scanning = False
        self._next_scan = 0
        self._next_ping = 0
        self.user_vols = dict(self.cfg.get("user_vols", {}) or {})
        self._build()
        self.poll()
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        nwid = self.nwid_var.get().strip()
        if re.fullmatch(r"[0-9a-fA-F]{16}", nwid) and self.zt.diagnose() == "ready":
            root.after(300, self.zt_connect)   # автоподключение к сохранённой сети

    def _build(self):
        pad = {"padx": 6, "pady": 3}
        c = self.cfg
        self.nwid_var = tk.StringVar(value=c.get("nwid"))
        self.name_var = tk.StringVar(value=c.get("name", "user"))
        self.host_var = tk.StringVar(value=c.get("host"))
        self.port_var = tk.StringVar(value=str(c.get("port", DEFAULT_PORT)))
        self.pw_var = tk.StringVar()
        self.zt_status = tk.StringVar(
            value="Введите код сети и нажмите «Подключиться» — ZeroTier поставится сам, если его нет.")
        self.nid_var = tk.StringVar(value="—")
        self.ip_var = tk.StringVar(value="—")
        self.mic_vol = tk.DoubleVar(value=c.get("mic_vol", 100))
        self.out_vol = tk.DoubleVar(value=c.get("out_vol", 100))
        self.mic_txt = tk.StringVar(value=f"{int(c.get('mic_vol', 100))}%")
        self.out_txt = tk.StringVar(value=f"{int(c.get('out_vol', 100))}%")
        self.ping_var = tk.StringVar(value="Пинг до хоста: —")
        self.lobby_status = tk.StringVar(
            value="Подключитесь к ZeroTier — комнаты друзей найдутся автоматически.")
        self.auto_var = tk.BooleanVar(value=bool(c.get("auto_scan", True)))

        f1 = ttk.LabelFrame(self.root, text="1. ZeroTier")
        f1.pack(fill="x", padx=8, pady=4)
        ttk.Label(f1, text="Код сети (Network ID):").grid(row=0, column=0, **pad)
        e = ttk.Entry(f1, textvariable=self.nwid_var, width=22)
        e.grid(row=0, column=1, **pad)
        e.bind("<Return>", lambda ev: self.zt_connect())
        self.btn_zt = ttk.Button(f1, text="Подключиться", command=self.zt_connect)
        self.btn_zt.grid(row=0, column=2, **pad)
        ttk.Label(f1, text="Ваш Node ID:").grid(row=1, column=0, sticky="e", **pad)
        ttk.Label(f1, textvariable=self.nid_var).grid(row=1, column=1, sticky="w", **pad)
        ttk.Button(f1, text="Копировать", command=lambda: self.copy(self.nid_var.get())
                   ).grid(row=1, column=2, **pad)
        ttk.Label(f1, text="Ваш ZeroTier-IP:").grid(row=2, column=0, sticky="e", **pad)
        ttk.Label(f1, textvariable=self.ip_var).grid(row=2, column=1, sticky="w", **pad)
        ttk.Button(f1, text="Копировать", command=lambda: self.copy(self.ip_var.get())
                   ).grid(row=2, column=2, **pad)
        ttk.Label(f1, textvariable=self.zt_status, wraplength=860, justify="left"
                  ).grid(row=3, column=0, columnspan=4, sticky="w", **pad)

        f2 = ttk.LabelFrame(self.root, text="2. Комната")
        f2.pack(fill="x", padx=8, pady=4)
        ttk.Label(f2, text="Ник").grid(row=0, column=0, **pad)
        ttk.Entry(f2, textvariable=self.name_var, width=14).grid(row=0, column=1, **pad)
        ttk.Label(f2, text="IP хоста").grid(row=0, column=2, **pad)
        ttk.Entry(f2, textvariable=self.host_var, width=16).grid(row=0, column=3, **pad)
        ttk.Label(f2, text="Порт").grid(row=0, column=4, **pad)
        ttk.Entry(f2, textvariable=self.port_var, width=6).grid(row=0, column=5, **pad)
        ttk.Label(f2, text="Пароль").grid(row=0, column=6, **pad)
        ttk.Entry(f2, textvariable=self.pw_var, width=10, show="*").grid(row=0, column=7, **pad)
        self.btn_create = ttk.Button(f2, text="Создать комнату", command=self.create_room,
                                     state="disabled")
        self.btn_create.grid(row=1, column=0, columnspan=3, sticky="we", **pad)
        self.btn_join = ttk.Button(f2, text="Войти в комнату", command=self.join_room,
                                   state="disabled")
        self.btn_join.grid(row=1, column=3, columnspan=3, sticky="we", **pad)
        self.btn_leave = ttk.Button(f2, text="Отключиться", command=self.disconnect,
                                    state="disabled")
        self.btn_leave.grid(row=1, column=6, columnspan=2, sticky="we", **pad)

        f3 = ttk.LabelFrame(self.root, text="3. Лобби — комнаты, найденные в вашей сети ZeroTier")
        f3.pack(fill="x", padx=8, pady=4)
        f3.columnconfigure(0, weight=1)
        self.lobby = ttk.Treeview(f3, columns=("room", "ip", "users", "ping"), show="headings",
                                  height=4, selectmode="browse")
        for col, txt, w, anc in (("room", "Комната (хост)", 330, "w"), ("ip", "Адрес", 150, "w"),
                                 ("users", "Игроков", 70, "center"), ("ping", "Пинг", 80, "center")):
            self.lobby.heading(col, text=txt)
            self.lobby.column(col, width=w, anchor=anc, stretch=(col == "room"))
        self.lobby.grid(row=0, column=0, sticky="we", **pad)
        self.lobby.bind("<<TreeviewSelect>>", self.on_lobby_select)
        self.lobby.bind("<Double-1>", lambda e: self.lobby_join())
        bf = ttk.Frame(f3)
        bf.grid(row=0, column=1, sticky="n", **pad)
        ttk.Button(bf, text="🔍 Найти сейчас", command=lambda: self.scan_lobby(True)
                   ).pack(fill="x", pady=1)
        ttk.Button(bf, text="📶 Проверить связь", command=self.check_link).pack(fill="x", pady=1)
        ttk.Button(bf, text="Войти в выбранную", command=self.lobby_join).pack(fill="x", pady=1)
        ttk.Checkbutton(bf, text="Искать автоматически", variable=self.auto_var,
                        command=lambda: self.cfg.update(auto_scan=self.auto_var.get())
                        ).pack(anchor="w", pady=(4, 0))
        ttk.Label(f3, textvariable=self.lobby_status, wraplength=860, justify="left"
                  ).grid(row=1, column=0, columnspan=2, sticky="w", **pad)

        main = ttk.Frame(self.root)
        main.pack(fill="both", expand=True, padx=8, pady=4)
        self.chat = scrolledtext.ScrolledText(main, state="disabled", wrap="word")
        self.chat.pack(side="left", fill="both", expand=True)
        self.chat.tag_config("sys", foreground="#888888")
        self.chat.tag_config("name", font=("TkDefaultFont", 10, "bold"))
        right = ttk.Frame(main)
        right.pack(side="right", fill="y", padx=(8, 0))
        ttk.Label(right, text="Участники").pack(anchor="w")
        self.users_lb = tk.Listbox(right, width=24, height=10, exportselection=False)
        self.users_lb.pack(fill="y", expand=True)
        self.users_lb.bind("<<ListboxSelect>>", self.on_user_select)
        self.uvol_label = tk.StringVar(value="Громкость участника: выберите его в списке")
        ttk.Label(right, textvariable=self.uvol_label, wraplength=190, justify="left"
                  ).pack(anchor="w", pady=(6, 0))
        self.uvol_var = tk.DoubleVar(value=100)
        self.uvol_scale = ttk.Scale(right, from_=0, to=200, variable=self.uvol_var,
                                    command=lambda v: self.on_uvol())
        self.uvol_scale.pack(fill="x")
        self.uvol_scale.state(["disabled"])
        self.uvol_scale.bind("<ButtonRelease-1>", lambda e: self.save_audio_prefs())
        self.btn_voice = ttk.Button(right, text="🎤 Войти в голос", command=self.toggle_voice,
                                    state="disabled")
        self.btn_voice.pack(fill="x", pady=(8, 2))
        self.mute_var = tk.BooleanVar()
        self.deaf_var = tk.BooleanVar()
        ttk.Checkbutton(right, text="Микрофон выкл.", variable=self.mute_var,
                        command=self.apply_mute).pack(anchor="w")
        ttk.Checkbutton(right, text="Звук выкл.", variable=self.deaf_var,
                        command=self.apply_mute).pack(anchor="w")
        ttk.Button(right, text="⚙ Настройки аудио…", command=self.open_audio_settings,
                   state="normal" if AUDIO_OK else "disabled").pack(fill="x", pady=(6, 2))
        ttk.Label(right, textvariable=self.ping_var).pack(anchor="w", pady=(4, 0))
        if not AUDIO_OK:
            ttk.Label(right, text="Нет sounddevice/numpy —\nголос недоступен",
                      foreground="red").pack()

        bottom = ttk.Frame(self.root)
        bottom.pack(fill="x", padx=8, pady=(0, 8))
        self.msg_var = tk.StringVar()
        self.entry = ttk.Entry(bottom, textvariable=self.msg_var)
        self.entry.pack(side="left", fill="x", expand=True)
        self.entry.bind("<Return>", lambda ev: self.send_msg())
        self.btn_photo = ttk.Button(bottom, text="🖼 Фото", command=self.send_photo,
                                    state="disabled")
        self.btn_photo.pack(side="left", padx=(6, 0))
        self.btn_clip = None
        if PIL_OK:
            self.btn_clip = ttk.Button(bottom, text="📋 Из буфера", command=self.paste_photo,
                                       state="disabled")
            self.btn_clip.pack(side="left", padx=(6, 0))
        ttk.Button(bottom, text="Отправить", command=self.send_msg).pack(side="left", padx=(6, 0))
        self.sys_msg(f"Данные приложения: {self.folder}")

    # --- служебное
    def poll(self):
        try:
            while True:
                fn = self.ui_q.get_nowait()
                try:
                    fn()
                except Exception:
                    traceback.print_exc()
        except queue.Empty:
            pass
        self.render_users()
        self.update_meter()
        now = time.time()
        if self.client and self.my_id is not None and now >= self._next_ping:
            self._next_ping = now + 3
            self.client.send({"t": "ping", "ts": time.perf_counter()})
        if (self.auto_var.get() and not self.client and not self.scanning
                and self.zt.state == "ready" and now >= self._next_scan):
            self.scan_lobby()
        self.root.after(100, self.poll)

    def ui(self, fn):
        self.ui_q.put(fn)

    def bg(self, work, done=None):
        def run():
            try:
                res, err = work(), None
            except Exception as e:
                res, err = None, e
            if done:
                self.ui(lambda: done(res, err))
        threading.Thread(target=run, daemon=True).start()

    def copy(self, text):
        if text and text != "—":
            self.root.clipboard_clear()
            self.root.clipboard_append(text)

    def sys_msg(self, text):
        self._append(f"* {text}\n", "sys")

    def _append(self, text, tag=None, name=None):
        self.chat.configure(state="normal")
        if name:
            self.chat.insert("end", name, "name")
        self.chat.insert("end", text, tag)
        self.chat.configure(state="disabled")
        self.chat.see("end")

    def render_users(self):
        rows, uids = [], []
        for uid, u in sorted(self.users.items()):
            if u["voice"]:
                if self.voice and uid == self.my_id:
                    sp = self.voice.speaking
                else:
                    sp = bool(self.voice and self.voice.is_speaking(uid))
                mark = "🗣 " if sp else "🔊 "
            else:
                mark = "    "
            rows.append(f"{mark}{u['name']}{' (вы)' if uid == self.my_id else ''}")
            uids.append(uid)
        if rows != self._last_users_view:
            self._last_users_view = rows
            self._row_uids = uids
            self.users_lb.delete(0, "end")
            for r in rows:
                self.users_lb.insert("end", r)
            if self.sel_uid in uids:
                self.users_lb.selection_set(uids.index(self.sel_uid))
            else:
                self.sel_uid = None
        sig = [(uid, self.users[uid]["name"]) for uid in uids] + [self.sel_uid, self.my_id]
        if sig != self._last_sig:      # ползунок участника трогаем только при смене состава/выбора
            self._last_sig = sig
            self.refresh_uvol()

    # --- ZeroTier
    def _port(self):
        try:
            return int(self.port_var.get())
        except ValueError:
            return DEFAULT_PORT

    def zt_connect(self):
        nwid = self.nwid_var.get().strip().lower()
        if not re.fullmatch(r"[0-9a-f]{16}", nwid):
            messagebox.showwarning("ZeroTier", "Код сети — это 16 символов (цифры и буквы a–f).")
            return
        self.nwid_var.set(nwid)
        self.cfg.update(nwid=nwid)          # запоминаем код сразу
        setup = None
        diag = self.zt.diagnose()
        if diag != "ready":
            if not IS_WIN:
                messagebox.showinfo("ZeroTier", manual_install_help())
                return
            if diag == "missing":
                ask = ("ZeroTier One не установлен.\n\nУстановить его автоматически? "
                       "Приложение скачает официальный установщик с zerotier.com и запустит его "
                       "тихо. Потребуется одно подтверждение Windows (UAC).")
                setup = "install"
            else:
                ask = ("ZeroTier установлен, но приложению нужно один раз получить к нему доступ "
                       "и открыть порт в брандмауэре.\n\nПродолжить? (потребуется подтверждение UAC)")
                setup = "access"
            if not messagebox.askyesno("ZeroTier", ask):
                return
        self.btn_zt.configure(state="disabled")
        self.zt.connect(nwid, lambda st, txt: self.ui(lambda: self.on_zt(st, txt)),
                        setup=setup, port=self._port())

    def on_zt(self, state, text):
        self.zt_status.set(text)
        if self.zt.node_id:
            self.nid_var.set(self.zt.node_id)
        if state == "ready":
            self.ip_var.set(self.zt.ip or "—")
            self._next_scan = 0          # сразу искать комнаты
            self.btn_zt.configure(state="normal")
            if not self.client:
                self.btn_create.configure(state="normal")
                self.btn_join.configure(state="normal")
        elif state == "error":
            self.btn_zt.configure(state="normal")
        else:
            self.btn_create.configure(state="disabled")
            self.btn_join.configure(state="disabled")

    # --- комната
    def _save_room(self):
        self.cfg.update(name=self.name_var.get(), host=self.host_var.get(), port=self._port())

    def create_room(self):
        port = self._port()
        if IS_WIN and not firewall_rules_ok(port):
            if messagebox.askyesno(
                    "Брандмауэр Windows",
                    f"Чтобы друзья могли подключиться, нужно открыть порт {port} (TCP и UDP) "
                    "в брандмауэре Windows.\n\nОткрыть сейчас? (потребуется подтверждение UAC)"):
                self.sys_msg(f"Открываю порт {port} в брандмауэре…")

                def done(ok, err):
                    self.sys_msg("Порт открыт." if ok else
                                 "Порт открыть не удалось — друзья могут не подключиться.")
                    self._start_room(port)
                self.bg(lambda: open_firewall(port), done)
                return
        self._start_room(port)

    def _start_room(self, port):
        nick = self.name_var.get().strip() or "user"
        try:
            self.server = Server(port, self.pw_var.get(), room=f"Комната {nick}")
            self.server.start()
        except OSError as e:
            messagebox.showerror("Сервер", f"Не удалось запустить комнату: {e}")
            self.server = None
            return
        self._save_room()
        self.sys_msg(f"Комната создана (порт {port}). Друзья найдут её в лобби сами; "
                     f"или дайте им ваш ZeroTier-IP: {self.zt.ip or self.ip_var.get()}")
        self._connect("127.0.0.1", port)

    def join_room(self):
        host = self.host_var.get().strip()
        if not host:
            messagebox.showwarning("Комната", "Введите ZeroTier-IP хоста.")
            return
        self._save_room()
        self._connect(host, self._port())

    def _connect(self, host, port):
        self.conn_host, self.conn_port = host, port
        self.btn_create.configure(state="disabled")
        self.btn_join.configure(state="disabled")
        client = NetClient(lambda m: self.ui(lambda: self.on_msg(m)))
        self.client = client

        def work():
            try:
                client.connect(host, port, self.name_var.get().strip() or "user", self.pw_var.get())
            except OSError as e:
                lines, verdict = diagnose_host(host, port, quick=True)
                raise RuntimeError(f"{e}\n\nДиагностика:\n  " + "\n  ".join(lines)
                                   + f"\n\n{verdict}")

        def done(_, err):
            if err:
                messagebox.showerror("Подключение", f"Не удалось подключиться: {err}")
                self.disconnect()
        self.bg(work, done)

    def disconnect(self):
        self.stop_voice()
        if self.client:
            self.client.close()
            self.client = None
        if self.server:
            self.server.stop()
            self.server = None
        self.users.clear()
        self.my_id = None
        ready = self.zt.state == "ready"
        self.btn_create.configure(state="normal" if ready else "disabled")
        self.btn_join.configure(state="normal" if ready else "disabled")
        self.btn_leave.configure(state="disabled")
        self.btn_voice.configure(state="disabled", text="🎤 Войти в голос")
        self.set_photo_buttons(False)
        self.ping_var.set("Пинг до хоста: —")
        self._next_scan = time.time() + 1
        self.sys_msg("Отключено")

    def on_msg(self, m):
        t = m.get("t")
        if t == "welcome":
            self.my_id = m["id"]
            self.users = {u["id"]: u for u in m["users"]}
            self.btn_leave.configure(state="normal")
            self.btn_voice.configure(state="normal" if AUDIO_OK else "disabled")
            self.set_photo_buttons(True)
            self.sys_msg("Подключено к комнате")
            for h in m.get("history", []):
                self._append(f": {h['text']}\n", name=f"[{h['ts']}] {h['name']}")
        elif t == "join":
            self.users[m["id"]] = {"id": m["id"], "name": m["name"], "voice": False}
            self.sys_msg(f"{m['name']} зашёл")
        elif t == "leave":
            u = self.users.pop(m["id"], None)
            if u:
                self.sys_msg(f"{u['name']} вышел")
        elif t == "voice":
            if m["id"] in self.users:
                self.users[m["id"]]["voice"] = m["on"]
        elif t == "msg":
            self._append(f": {m['text']}\n", name=f"[{m['ts']}] {m['name']}")
        elif t == "img":
            self.show_image(m)
        elif t == "pong":
            try:
                ms = (time.perf_counter() - float(m["ts"])) * 1000
                self.ping_var.set(f"Пинг до хоста: {ms:.0f} мс")
            except (KeyError, TypeError, ValueError):
                pass
        elif t == "error":
            messagebox.showerror("Комната", m.get("text", "Ошибка"))
        elif t == "disconnected":
            if self.client:
                self.disconnect()

    def send_msg(self):
        text = self.msg_var.get().strip()
        if text and self.client:
            self.client.send({"t": "msg", "text": text})
        self.msg_var.set("")

    # --- голос
    def toggle_voice(self):
        if self.voice:
            self.stop_voice()
        else:
            self.start_voice()

    def start_voice(self):
        if not AUDIO_OK or self.my_id is None or not self.client:
            return
        try:
            self.voice = Voice(
                self.my_id, self.conn_host, self.conn_port,
                in_dev=find_device("in", self.cfg.get("in_dev", "")),
                out_dev=find_device("out", self.cfg.get("out_dev", "")),
                in_gain=self.mic_vol.get() / 100.0, out_gain=self.out_vol.get() / 100.0,
                user_gain=self.user_volume)
            self.voice.start()
        except Exception as e:
            self.voice = None
            messagebox.showerror("Голос", f"Не удалось открыть аудиоустройства:\n{e}\n\n"
                                 "Выберите другие устройства в «Настройки аудио».")
            return
        self.apply_mute()
        self.client.send({"t": "voice", "on": True})
        self.users[self.my_id]["voice"] = True
        self.btn_voice.configure(text="📴 Выйти из голоса")

    def stop_voice(self):
        if self.voice:
            v, self.voice = self.voice, None
            v.stop()
            if self.client and self.my_id is not None:
                self.client.send({"t": "voice", "on": False})
            if self.my_id in self.users:
                self.users[self.my_id]["voice"] = False
        self.btn_voice.configure(text="🎤 Войти в голос")

    def apply_mute(self):
        if self.voice:
            self.voice.muted = self.mute_var.get()
            self.voice.deafened = self.deaf_var.get()

    # --- лобби и проверка связи
    def scan_lobby(self, manual=False):
        if self.scanning:
            return
        if self.zt.state != "ready" or not self.zt.ip:
            if manual:
                messagebox.showinfo("Лобби", "Сначала подключитесь к сети ZeroTier (шаг 1).")
            return
        self.scanning = True
        self.lobby_status.set("Ищу комнаты в сети ZeroTier…")
        ip, cidr = self.zt.ip, self.zt.cidr or f"{self.zt.ip}/24"
        ports = sorted({self._port(), DEFAULT_PORT})
        extra = [self.host_var.get().strip()]

        def done(res, err):
            self.scanning = False
            self._next_scan = time.time() + 8
            if self.client:
                return
            if err:
                self.lobby_status.set(f"Поиск не удался: {err}")
                return
            self.fill_lobby(res or [])
        self.bg(lambda: scan_lobby(cidr, ip, ports, extra), done)

    def fill_lobby(self, rooms):
        keep = self.lobby.selection()
        self._lobby_prog = True
        self.lobby_rooms = {}
        self.lobby.delete(*self.lobby.get_children())
        for r in rooms:
            iid = f"{r['ip']}:{r['port']}"
            self.lobby_rooms[iid] = r
            title = ("🔒 " if r["pw"] else "") + f"{r['room']}  ({r['host']})"
            self.lobby.insert("", "end", iid=iid, values=(
                title, r["ip"] if r["port"] == DEFAULT_PORT else iid, r["users"],
                f"{r['ping']:.0f} мс"))
        for k in keep:
            if k in self.lobby_rooms:
                self.lobby.selection_set(k)
        self._lobby_prog = False
        if rooms:
            self.lobby_status.set(f"Найдено комнат: {len(rooms)}. Двойной клик — войти. "
                                  "Обновляется каждые 8 секунд.")
        else:
            self.lobby_status.set("Комнат пока не видно. Друг должен нажать «Создать комнату» "
                                  "(и быть в той же сети ZeroTier со статусом «Готово»). "
                                  "Можно ввести его IP вручную и нажать «Проверить связь».")

    def _lobby_selected(self):
        sel = self.lobby.selection()
        return self.lobby_rooms.get(sel[0]) if sel else None

    def on_lobby_select(self, _ev=None):
        r = None if self._lobby_prog else self._lobby_selected()
        if r:
            self.host_var.set(r["ip"])
            self.port_var.set(str(r["port"]))

    def lobby_join(self):
        r = self._lobby_selected()
        if not r or self.client or self.zt.state != "ready":
            return
        self.host_var.set(r["ip"])
        self.port_var.set(str(r["port"]))
        if r["pw"] and not self.pw_var.get():
            pw = simpledialog.askstring("Пароль комнаты", f"Комната «{r['room']}» защищена паролем:",
                                        show="*", parent=self.root)
            if pw is None:
                return
            self.pw_var.set(pw)
        self.join_room()

    def check_link(self):
        host = self.host_var.get().strip()
        if not host:
            messagebox.showwarning("Проверка связи", "Введите IP хоста (или выберите комнату в лобби).")
            return
        port = self._port()
        self.lobby_status.set(f"Проверяю связь с {host}…")

        def done(res, err):
            if err or not res:
                self.lobby_status.set(f"Проверка не удалась: {err}")
                return
            lines, verdict = res
            self.lobby_status.set(verdict)
            self.sys_msg(f"Проверка связи с {host}:{port}")
            for ln in lines:
                self.sys_msg("   " + ln)
            self.sys_msg(verdict)
            messagebox.showinfo("Проверка связи", f"{host}:{port}\n\n" + "\n".join(lines)
                                + "\n\n" + verdict)
        self.bg(lambda: diagnose_host(host, port), done)

    # --- громкость и устройства
    def user_volume(self, sid):
        """Множитель громкости участника (вызывается из аудио-потока)."""
        try:
            return self.user_vols.get(self.users[sid]["name"], 100) / 100.0
        except Exception:
            return 1.0

    def on_user_select(self, _ev=None):
        sel = self.users_lb.curselection()
        self.sel_uid = self._row_uids[sel[0]] if sel and sel[0] < len(self._row_uids) else None
        self.refresh_uvol()

    def refresh_uvol(self):
        u = self.users.get(self.sel_uid)
        if u is None:
            self.uvol_label.set("Громкость участника: выберите его в списке")
        elif self.sel_uid == self.my_id:
            self.uvol_label.set("Свою громкость задаёт «Настройки аудио»")
        if u is None or self.sel_uid == self.my_id:
            self.uvol_scale.state(["disabled"])
            return
        v = self.user_vols.get(u["name"], 100)
        self._uvol_lock = True
        self.uvol_var.set(v)
        self._uvol_lock = False
        self.uvol_label.set(f"Громкость «{u['name']}»: {v}%")
        self.uvol_scale.state(["!disabled"])

    def on_uvol(self):
        if self._uvol_lock:
            return
        u = self.users.get(self.sel_uid)
        if u is None or self.sel_uid == self.my_id:
            return
        v = int(round(self.uvol_var.get()))
        self.user_vols[u["name"]] = v
        self.uvol_label.set(f"Громкость «{u['name']}»: {v}%")

    def on_master_vol(self):
        m, o = int(round(self.mic_vol.get())), int(round(self.out_vol.get()))
        self.mic_txt.set(f"{m}%")
        self.out_txt.set(f"{o}%")
        if self.voice:
            self.voice.in_gain, self.voice.out_gain = m / 100.0, o / 100.0

    def save_audio_prefs(self):
        self.cfg.update(mic_vol=int(round(self.mic_vol.get())),
                        out_vol=int(round(self.out_vol.get())),
                        user_vols=self.user_vols)

    def open_audio_settings(self):
        if not AUDIO_OK:
            return
        if self.audio_win is not None and self.audio_win.winfo_exists():
            self.audio_win.lift()
            return
        win = self.audio_win = tk.Toplevel(self.root)
        win.title("Настройки аудио")
        win.resizable(False, False)
        win.transient(self.root)
        f = ttk.Frame(win, padding=12)
        f.pack(fill="both", expand=True)
        f.columnconfigure(1, weight=1)
        ttk.Label(f, text="Устройство ввода (микрофон):").grid(row=0, column=0, columnspan=3, sticky="w")
        self.cb_in = ttk.Combobox(f, state="readonly", width=58)
        self.cb_in.grid(row=1, column=0, columnspan=3, sticky="we", pady=(2, 8))
        ttk.Label(f, text="Устройство вывода (динамики / наушники):").grid(row=2, column=0, columnspan=3, sticky="w")
        self.cb_out = ttk.Combobox(f, state="readonly", width=58)
        self.cb_out.grid(row=3, column=0, columnspan=3, sticky="we", pady=(2, 8))
        ttk.Button(f, text="Обновить список устройств", command=self.refresh_devices
                   ).grid(row=4, column=0, columnspan=3, sticky="w", pady=(0, 6))
        ttk.Separator(f).grid(row=5, column=0, columnspan=3, sticky="we", pady=6)
        for row, (text, var, txt) in enumerate((("Громкость микрофона", self.mic_vol, self.mic_txt),
                                                ("Громкость звука", self.out_vol, self.out_txt)), start=6):
            ttk.Label(f, text=text).grid(row=row, column=0, sticky="w", pady=3)
            sc = ttk.Scale(f, from_=0, to=200, variable=var, length=260,
                           command=lambda v: self.on_master_vol())
            sc.grid(row=row, column=1, sticky="we", padx=8)
            sc.bind("<ButtonRelease-1>", lambda e: self.save_audio_prefs())
            ttk.Label(f, textvariable=txt, width=6, anchor="e").grid(row=row, column=2, sticky="e")
        ttk.Label(f, text="Уровень микрофона").grid(row=8, column=0, sticky="w", pady=3)
        self.level_bar = ttk.Progressbar(f, maximum=100, length=260)
        self.level_bar.grid(row=8, column=1, columnspan=2, sticky="we", padx=8)
        ttk.Label(f, text="Шкала работает, пока вы в голосовом канале. 100% — без изменений, "
                          "до 200% — усиление.", foreground="#888888", wraplength=480,
                  justify="left").grid(row=9, column=0, columnspan=3, sticky="w", pady=(2, 0))
        ttk.Button(f, text="Закрыть", command=win.destroy).grid(row=10, column=2, sticky="e", pady=(10, 0))
        self.cb_in.bind("<<ComboboxSelected>>", lambda e: self.on_device_change("in"))
        self.cb_out.bind("<<ComboboxSelected>>", lambda e: self.on_device_change("out"))
        self.fill_devices()

    def fill_devices(self):
        self._devs = {"in": list_audio_devices("in"), "out": list_audio_devices("out")}
        for kind, cb, key in (("in", self.cb_in, "in_dev"), ("out", self.cb_out, "out_dev")):
            labels = [lab for _, lab in self._devs[kind]]
            cb["values"] = [DEFAULT_DEV] + labels
            saved = self.cfg.get(key, "")
            cb.current(labels.index(saved) + 1 if saved in labels else 0)

    def refresh_devices(self):
        if not self.voice:      # PortAudio можно перечитать только когда нет открытых потоков
            try:
                sd._terminate()
                sd._initialize()
            except Exception:
                pass
        self.fill_devices()

    def on_device_change(self, kind):
        cb, key = (self.cb_in, "in_dev") if kind == "in" else (self.cb_out, "out_dev")
        n = cb.current()
        old = self.cfg.get(key, "")
        self.cfg.update(**{key: "" if n <= 0 else self._devs[kind][n - 1][1]})
        if self.voice:
            try:
                self.voice.set_devices(find_device("in", self.cfg.get("in_dev", "")),
                                       find_device("out", self.cfg.get("out_dev", "")))
            except Exception as e:
                self.cfg.update(**{key: old})
                self.fill_devices()
                messagebox.showerror("Аудио", f"Не удалось переключить устройство:\n{e}\n\n"
                                     "Оставлено прежнее.", parent=self.audio_win)

    def update_meter(self):
        w = self.audio_win
        if w is None or not w.winfo_exists():
            return
        self.level_bar["value"] = min(100.0, (self.voice.level if self.voice else 0.0) / 40.0)

    # --- фото
    def set_photo_buttons(self, on):
        for b in (self.btn_photo, self.btn_clip):
            if b:
                b.configure(state="normal" if on else "disabled")

    def send_photo(self):
        if not self.client:
            return
        paths = filedialog.askopenfilenames(
            title="Выберите фото",
            filetypes=[("Изображения", "*.png *.jpg *.jpeg *.gif *.webp *.bmp"),
                       ("Все файлы", "*.*")])
        if paths:
            self._send_images([lambda p=p: prepare_image(p) for p in paths])

    def paste_photo(self):
        if not self.client or not PIL_OK:
            return
        try:
            clip = ImageGrab.grabclipboard()
        except Exception as e:
            messagebox.showwarning("Фото", f"Не удалось прочитать буфер обмена: {e}")
            return
        if isinstance(clip, (list, tuple)):          # скопированы файлы
            files = [f for f in clip if str(f).lower().endswith(IMG_EXT)]
            if files:
                self._send_images([lambda f=f: prepare_image(f) for f in files])
                return
            clip = None
        if clip is None:
            messagebox.showinfo("Фото", "В буфере обмена нет изображения.\n"
                                "Скопируйте картинку или сделайте скриншот и нажмите ещё раз.")
            return
        self._send_images([lambda im=clip: prepare_pil(im, "clipboard")])

    def _send_images(self, loaders):
        client = self.client

        def work():
            errs = []
            for ld in loaders:
                try:
                    raw, fname = ld()
                    client.send({"t": "img", "fname": fname,
                                 "data": base64.b64encode(raw).decode("ascii")})
                except Exception as e:
                    errs.append(str(e))
            return errs

        def done(errs, err):
            errs = [str(err)] if err else errs
            if errs:
                messagebox.showwarning("Фото", "\n".join(errs))
        self.bg(work, done)

    def show_image(self, m):
        try:
            raw = base64.b64decode(m.get("data", ""))
        except Exception:
            return
        if not raw or len(raw) > MAX_IMG_BYTES or sniff_image(raw) is None:
            return
        fname = safe_name(m.get("fname", "image"))
        path = None
        try:
            folder = self.folder / "received"
            folder.mkdir(exist_ok=True)
            base = f"{time.strftime('%Y%m%d_%H%M%S')}_{fname}"
            path, n = folder / base, 1
            while path.exists():
                path = folder / f"{n}_{base}"
                n += 1
            path.write_bytes(raw)
        except OSError:
            path = None
        photo = make_photo(raw, 320)
        chat = self.chat
        chat.configure(state="normal")
        chat.insert("end", f"[{m.get('ts', '')}] {m.get('name', '?')}", "name")
        chat.insert("end", f": 🖼 {fname}\n")
        if photo:
            tag = f"img{len(self.img_refs)}"
            self.img_refs.append(photo)
            idx = chat.index("end-1c")
            chat.image_create(idx, image=photo, padx=4, pady=4)
            chat.tag_add(tag, idx)
            if path:
                chat.tag_bind(tag, "<Button-1>", lambda e, p=path: self.view_image(p))
                chat.tag_bind(tag, "<Enter>", lambda e: chat.configure(cursor="hand2"))
                chat.tag_bind(tag, "<Leave>", lambda e: chat.configure(cursor=""))
            chat.insert("end", "\n")
        else:
            why = "превью недоступно" + ("" if PIL_OK else " (нужен pillow)")
            chat.insert("end", f"   [{why}; файл: {path or 'не сохранён'}]\n", "sys")
        chat.configure(state="disabled")
        chat.see("end")

    def view_image(self, path):
        try:
            raw = Path(path).read_bytes()
        except OSError:
            return
        win = tk.Toplevel(self.root)
        win.title(Path(path).name)
        side = int(min(win.winfo_screenwidth(), win.winfo_screenheight()) * 0.8)
        photo = make_photo(raw, side)
        if photo is None:
            win.destroy()
            messagebox.showinfo("Фото", f"Не удалось показать изображение.\nФайл: {path}")
            return
        lbl = ttk.Label(win, image=photo)
        lbl.image = photo
        lbl.pack(padx=6, pady=6)
        bar = ttk.Frame(win)
        bar.pack(pady=(0, 8))
        ttk.Button(bar, text="Сохранить как…", command=lambda: self.save_image(path)
                   ).pack(side="left", padx=4)
        ttk.Button(bar, text="Закрыть", command=win.destroy).pack(side="left", padx=4)
        win.bind("<Escape>", lambda e: win.destroy())

    def save_image(self, path):
        dst = filedialog.asksaveasfilename(initialfile=Path(path).name,
                                           defaultextension=Path(path).suffix)
        if dst:
            try:
                shutil.copyfile(path, dst)
            except OSError as e:
                messagebox.showerror("Фото", f"Не удалось сохранить: {e}")

    def on_close(self):
        self.save_audio_prefs()
        self._save_room()
        try:
            self.disconnect()
        except Exception:
            pass
        self.root.destroy()


# ───────────────────────── Запуск ─────────────────────────
def ensure_deps():
    """Предлагает доустановить numpy/sounddevice (голос) и pillow (фото) через pip и перезапускается."""
    missing, what = [], []
    if not AUDIO_OK:
        missing += ["numpy", "sounddevice"]
        what.append("голоса — numpy и sounddevice")
    if not PIL_OK:
        missing.append("pillow")
        what.append("фото любых форматов и вставки из буфера — pillow")
    if not missing or getattr(sys, "frozen", False) or os.environ.get("ZCHAT_PIP_TRIED"):
        return
    root = tk.Tk()
    root.withdraw()
    if messagebox.askyesno(APP_NAME, "Для работы приложения нужны пакеты:\n  • "
                           + "\n  • ".join(what) + "\n\nУстановить автоматически через pip?",
                           parent=root):
        os.environ["ZCHAT_PIP_TRIED"] = "1"
        wait = tk.Toplevel(root)
        wait.title(APP_NAME)
        ttk.Label(wait, text="Устанавливаю пакеты, подождите…", padding=20).pack()
        wait.update()
        r = subprocess.run([sys.executable, "-m", "pip", "install"] + missing,
                           capture_output=True, text=True)
        wait.destroy()
        if r.returncode == 0:
            root.destroy()
            subprocess.Popen([sys.executable] + sys.argv)
            sys.exit(0)
        messagebox.showerror("pip", (r.stdout + r.stderr)[-1500:], parent=root)
    root.destroy()


def main():
    ensure_deps()
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
