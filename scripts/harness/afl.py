"""Builds AFL++ with its QEMU mode, at pinned commits, once into a cache, for
`scripts/check-fuzz.sh` (pmatos/monk#16,
docs/decisions/testing-and-harness-generated.md#fuzzing).

Usage: afl.py

It prints the directory that holds `afl-fuzz`, `afl-showmap` and
`afl-qemu-bridge`, building them first if the cache lacks them. Build logs
go to stderr so stdout holds only the directory. Distributions'
AFL++ packages leave out QEMU mode, so it builds AFL++ from source, and no
step needs root. It exits with 2, and says why on standard error, when it
cannot build them: first of all when a tool that the build needs is missing,
which it names.

QEMU mode has two backends. `afl-qemu-trace` is QEMU 5.2, which cannot run
the AVX instructions of Mojo's runtime libraries, so this builds only
`afl-qemu-bridge`, QEMU 10.2. Its build needs, besides `git`, `make` and
a C compiler: `python3` with its `venv` module, `ninja`, `pkg-config`
and GLib's development files (`glib-2.0`, `gthread-2.0` and
`gmodule-2.0`), and it fetches QEMU's subprojects; on Debian and Ubuntu,
the packages `python3-venv`, `ninja-build`, `pkg-config` and
`libglib2.0-dev`.

The cache is `$MONK_AFL_CACHE`, or `monk/afl` under `$XDG_CACHE_HOME` or
`~/.cache`. Git checks each fetched commit's hash (`pinned.py`).
"""

import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from pinned import fetch, git_env

# AFL++ v5.03c, and the commit of qemu-libafl-bridge that it names as its
# submodule qemu_bridge/qemu-libafl-bridge.
AFL = "dbaf11913c1b2702dee5b4d3dcfffd52f1defe50"
BRIDGE = "c5ce3aade3a142a7e4fcf8cb1208b331dee0ddc1"
AFL_URL = "https://github.com/AFLplusplus/AFLplusplus.git"
BRIDGE_URL = "https://github.com/AFLplusplus/qemu-libafl-bridge.git"
TOOLS = ["git", "make", "cc", "python3", "ninja", "pkg-config"]
GLIB = ["glib-2.0", "gthread-2.0", "gmodule-2.0"]
BINARIES = ["afl-fuzz", "afl-showmap", "afl-qemu-bridge"]


def cache_root() -> Path:
    if "MONK_AFL_CACHE" in os.environ:
        return Path(os.environ["MONK_AFL_CACHE"])
    base = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    return Path(base) / "monk" / "afl"


def missing() -> list[str]:
    """The tools and GLib modules that the build needs and cannot find."""
    absent = [t for t in TOOLS if shutil.which(t) is None]
    if (
        "python3" not in absent
        and subprocess.run(
            ["python3", "-c", "import venv, ensurepip"], check=False
        ).returncode
    ):
        absent.append("Python's venv module")
    if "pkg-config" not in absent:
        absent += [
            f"pkg-config module {m}"
            for m in GLIB
            if subprocess.run(["pkg-config", "--exists", m], check=False).returncode
        ]
    return absent


def build(work: Path) -> Path:
    """Builds the binaries in `work`; the directory that holds them."""
    afl = work / "AFLplusplus"
    fetch(AFL_URL, AFL, afl)
    gitlink = subprocess.run(
        ["git", "-C", str(afl), "rev-parse", "HEAD:qemu_bridge/qemu-libafl-bridge"],
        check=True,
        capture_output=True,
        text=True,
        env=git_env(),
    ).stdout.strip()
    if gitlink != BRIDGE:
        raise RuntimeError(f"AFL++ {AFL} names QEMU bridge {gitlink}, not {BRIDGE}")
    fetch(BRIDGE_URL, BRIDGE, afl / "qemu_bridge" / "qemu-libafl-bridge")
    env = {**git_env(), "NO_PYTHON": "1"}
    jobs = str(os.cpu_count() or 1)
    subprocess.run(
        ["make", "-C", str(afl), "-j", jobs, "afl-fuzz", "afl-showmap"],
        check=True,
        stdout=sys.stderr,
        env=env,
    )
    # NO_CHECKOUT keeps the script from checking out the submodule again.
    subprocess.run(
        ["./build_qemu_bridge_support.sh"],
        cwd=afl / "qemu_bridge",
        check=True,
        stdout=sys.stderr,
        env={**env, "CPU_TARGET": platform.machine(), "NO_CHECKOUT": "1"},
    )
    out = work / "out"
    out.mkdir()
    for b in BINARIES:
        shutil.copy2(afl / b, out / b)
    return out


def provision() -> Path:
    """The directory of the binaries, built at the pinned commits."""
    final = cache_root() / f"{AFL[:12]}-{BRIDGE[:12]}"
    if all((final / b).is_file() for b in BINARIES):
        return final
    absent = missing()
    if absent:
        raise RuntimeError("AFL++'s QEMU mode needs " + ", ".join(absent))
    final.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=final.parent) as tmp:
        built = build(Path(tmp))
        try:
            built.rename(final)
        except OSError:
            if not all((final / b).is_file() for b in BINARIES):
                raise
    return final


def main() -> int:
    if len(sys.argv) != 1:
        print("usage: afl.py", file=sys.stderr)
        return 2
    try:
        path = provision()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as err:
        print(f"afl: cannot build AFL++ with QEMU mode: {err}", file=sys.stderr)
        return 2
    print(path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
