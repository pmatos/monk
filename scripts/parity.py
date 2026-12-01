"""Compares monk with funk, byte for byte, on the koan test corpus.

Usage: python3 -I scripts/parity.py FUNK MONK [--corpus DIR] [--jobs N]
       [--work DIR] [--part I/N]

FUNK and MONK are the paths of the two executables. For every .koan file
under the corpus (tests/koan of the checkout that holds this script, by
default), and for the
text of every [[reject]] entry of its reject/*.toml files, given on standard
input as `-`, it runs `fmt`, `verify`, `verify --json`, `asm`,
`asm --json`, `build -o out` and `build --json -o out` with each
executable. It maps funk's standard output and error through the renames of
the port, `funk` to `monk` and `fir` to `koan` as whole words, and
reports every run whose exit status, standard output or standard error then
differ.

The assembly is funk's byte for byte, comments included, so it is compared
as it is: the standard output of `asm`, and the `text` of a JSON report,
which the renames skip. A build runs in a fresh directory of its own for each
executable, under the work directory, with the output path `out`, so both
reports name the same paths. The number in the name of a build's hidden
directory, `.monk-build.PID.N`, is its process's id, and is ignored. Each
build also has to leave the same files in its directory, with the same
bytes: the object file `out.o` and the executable `out`.

For each canonical .koan file with a .toml beside it, the executables that
the two builds of `build --json` wrote then run each of its tests, as
`./out --memory FUNC ARGS...`, as the harness runs native code: under a
data limit of 1 GiB and with address space randomisation off (`setarch
-R`), so that an address comes out the same in both runs. Their exit
statuses, standard outputs and standard errors must be the same.

`--part I/N` checks only the inputs whose place in the list is I modulo N,
so that a long check can run in pieces. It exits with 0 when none differ, 1
when some do, and 2 on a usage error.
"""

import argparse
import concurrent.futures
import difflib
import os
import pathlib
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tomllib

COMMANDS = (["fmt"], ["verify"], ["verify", "--json"], ["asm"], ["asm", "--json"])
BUILDS = (["build", "-o", "out"], ["build", "--json", "-o", "out"])
HIDDEN = re.compile(rb"\.monk-build\.\d+\.")
DATA_LIMIT = 1 << 30
RUN_TIMEOUT = 20
NATIVE = threading.Lock()
"""Held by the one native run at a time. The corpus divides by zero on
purpose, and a host that collects crashes, as systemd-coredump does, has
been seen to SIGKILL the process that makes many crash at once."""
CRASH_PAUSE = 0.05
"""Seconds to wait after a native run that a signal ended, so that crashes
come at most about 20 a second."""
RENAMES = ((re.compile(rb"\bfunk\b"), b"monk"), (re.compile(rb"\bfir\b"), b"koan"))
DEFAULT_CORPUS = pathlib.Path(__file__).resolve().parent.parent / "tests" / "koan"


def renamed(data):
    """Funk's output with the port's renames applied."""
    for pattern, new in RENAMES:
        data = pattern.sub(new, data)
    return data


def text_bytes(text):
    """The bytes of a reject text: a string, or a list of strings and
    bytes for a text that is not UTF-8."""
    if isinstance(text, str):
        return text.encode()
    return b"".join(t.encode() if isinstance(t, str) else bytes([t]) for t in text)


def inputs(corpus):
    """Each input as (name, argument, stdin): the .koan files by path, and
    the reject texts on standard input."""
    out = []
    for path in sorted(corpus.rglob("*.koan")):
        out.append((str(path.relative_to(corpus)), str(path), b""))
    for toml in sorted((corpus / "reject").glob("*.toml")):
        with open(toml, "rb") as f:
            entries = tomllib.load(f).get("reject", [])
        for i, entry in enumerate(entries):
            name = f"{toml.relative_to(corpus)}[{i}]"
            out.append((name, "-", text_bytes(entry["text"])))
    return out


KILLED = -9
"""The status of a run that SIGKILL ended. Neither executable, nor the code
that they build, sends it, so it comes from outside, such as a host's
watchdog, and the run is made again, up to TRIES times in all."""
TRIES = 3


def run(binary, args, stdin, cwd=None):
    """The exit status, standard output and standard error of a run."""

    def once():
        return subprocess.run(
            [binary, *args],
            input=stdin,
            capture_output=True,
            timeout=600,
            cwd=cwd,
            check=False,
        )

    done = once()
    for _ in range(TRIES - 1):
        if done.returncode != KILLED:
            break
        done = once()
    return done.returncode, done.stdout, done.stderr


def renamed_stdout(args, data):
    """funk's standard output with the port's renames applied, except to the
    assembly: all of `asm`'s, and the `text` of each report of
    `asm --json`, its last field, which no earlier field's string can
    spell, since a JSON string escapes its quotes."""
    if args[0] != "asm":
        return renamed(data)
    if "--json" not in args:
        return data
    lines = []
    for line in data.split(b"\n"):
        head, sep, text = line.partition(b',"text":"')
        lines.append(renamed(head) + sep + text)
    return b"\n".join(lines)


def differences(label, funk_ran, monk_ran):
    """The differences between two runs, each (status, stdout, stderr), as
    lines."""
    f_status, f_out, f_err = funk_ran
    m_status, m_out, m_err = monk_ran
    found = []
    if f_status != m_status:
        found.append(f"{label}: exit status {f_status} (funk) != {m_status} (monk)")
    for stream, a, b in (("stdout", f_out, m_out), ("stderr", f_err, m_err)):
        if a != b:
            diff = difflib.unified_diff(
                a.decode(errors="replace").splitlines(),
                b.decode(errors="replace").splitlines(),
                "funk",
                "monk",
                lineterm="",
                n=1,
            )
            shown = "\n    ".join(list(diff)[:12])
            found.append(f"{label}: {stream} differs\n    {shown}")
    return found


def compare(funk, monk, name, args, stdin):
    """The differences between the two runs on one input, as lines."""
    f_status, f_out, f_err = run(funk, args, stdin)
    m_status, m_out, m_err = run(monk, args, stdin)
    f_ran = (f_status, renamed_stdout(args, f_out), renamed(f_err))
    m_ran = (m_status, m_out, m_err)
    return differences(f"{name}: {' '.join(args)}", f_ran, m_ran)


def files_in(directory):
    """Each file that a build left in `directory`, with its bytes, by name,
    with a hidden directory's process id left out."""
    out = {}
    for path in sorted(directory.rglob("*")):
        name = HIDDEN.sub(b".monk-build.PID.", bytes(path.relative_to(directory)))
        out[name] = path.read_bytes() if path.is_file() else b"<dir>"
    return out


def compare_build(funk, monk, work, name, args, stdin):
    """The differences between the two builds of one input, as lines, and
    the directories that they built in."""
    dirs = []
    rans = []
    for tool, binary in (("funk", funk), ("monk", monk)):
        d = work / tool
        d.mkdir(parents=True)
        status, out, err = run(binary, args, stdin, cwd=d)
        if tool == "funk":
            out, err = renamed(out), renamed(err)
        hide = HIDDEN.sub
        rans.append(
            (status, hide(b".monk-build.PID.", out), hide(b".monk-build.PID.", err))
        )
        dirs.append(d)
    label = f"{name}: {' '.join(args)}"
    found = differences(label, rans[0], rans[1])
    f_files, m_files = files_in(dirs[0]), files_in(dirs[1])
    if sorted(f_files) != sorted(m_files):
        found.append(
            f"{label}: files {sorted(f_files)} (funk) != {sorted(m_files)} (monk)"
        )
    for f in sorted(set(f_files) & set(m_files)):
        if f_files[f] != m_files[f]:
            found.append(f"{label}: the bytes of {f.decode()} differ")
    return found, dirs, rans[1][0]


def limit_data():
    """Sets the limits on the data and the address space of this process to
    DATA_LIMIT, or to their soft limits when those are lower, as the
    harness does for native code. It also turns core dumps off: the corpus
    divides by zero on purpose thousands of times, and a host that collects
    every core, as systemd-coredump does, ends the run that dumps them."""
    for r in (resource.RLIMIT_DATA, resource.RLIMIT_AS):
        soft, _ = resource.getrlimit(r)
        cap = DATA_LIMIT if soft == resource.RLIM_INFINITY else min(soft, DATA_LIMIT)
        resource.setrlimit(r, (cap, cap))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run_native(directory, func, args):
    """The exit status, standard output and standard error of a run of the
    executable `out` in `directory`; a run that does not end in time gives
    the status `timeout`."""
    cmd = ["setarch", "-R", "./out", "--memory", func, *args]
    with NATIVE:
        return run_native_alone(cmd, directory)


def run_native_alone(cmd, directory):
    """`run_native`'s run of `cmd` in `directory`, with no other native run
    at the same time."""

    def once():
        done = subprocess.run(
            cmd,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=RUN_TIMEOUT,
            cwd=directory,
            preexec_fn=limit_data,
            check=False,
        )
        if done.returncode < 0:
            time.sleep(CRASH_PAUSE)
        return done

    try:
        done = once()
        for _ in range(TRIES - 1):
            if done.returncode != KILLED:
                break
            done = once()
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""
    return done.returncode, done.stdout, done.stderr


def native_tests(koan):
    """The runs that the .toml beside the canonical file `koan` gives, as
    (func, args)."""
    toml = koan.with_suffix(".toml")
    if not toml.is_file():
        return []
    with open(toml, "rb") as f:
        tests = tomllib.load(f).get("tests", [])
    return [(t["func"], [str(a) for a in t.get("args", [])]) for t in tests]


def compare_runs(dirs, name, tests):
    """The differences between the runs of the two built executables, as
    lines, and the number of runs."""
    found = []
    for func, args in tests:
        label = f"{name}: run {func} {' '.join(args)}"
        found += differences(
            label, run_native(dirs[0], func, args), run_native(dirs[1], func, args)
        )
    return found, len(tests)


def check_build(funk, monk, work, corpus, item, build):
    """The differences of one build of one input and, for a canonical file
    built with --json, of the runs of its executables; and the number of
    those runs."""
    name, arg, stdin = item
    found, dirs, status = compare_build(funk, monk, work, name, [*build, arg], stdin)
    runs = 0
    canonical = arg != "-" and pathlib.Path(arg).parent == corpus / "canonical"
    if "--json" in build and canonical and status == 0:
        more, runs = compare_runs(dirs, name, native_tests(pathlib.Path(arg)))
        found += more
    shutil.rmtree(work)
    return found, runs


def main():
    """Runs the comparison and returns the exit status."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("funk", help="the funk executable")
    parser.add_argument("monk", help="the monk executable")
    parser.add_argument("--corpus", type=pathlib.Path, default=DEFAULT_CORPUS)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--work", type=pathlib.Path, help="where builds run")
    parser.add_argument(
        "--part", default="0/1", help="I/N: every Nth input from the Ith"
    )
    a = parser.parse_args()
    if not (a.corpus / "reject").is_dir():
        parser.error(f"{a.corpus} holds no reject/ directory")
    part, _, parts = a.part.partition("/")
    if not (part.isdigit() and parts.isdigit() and int(part) < int(parts)):
        parser.error(f"--part {a.part} is not I/N with I below N")
    corpus = a.corpus.resolve()
    funk, monk = os.path.abspath(a.funk), os.path.abspath(a.monk)
    items = inputs(corpus)[int(part) :: int(parts)]
    runs = [(name, args, arg, stdin) for name, arg, stdin in items for args in COMMANDS]
    builds = [(item, build) for item in items for build in BUILDS]
    found = []
    native = 0
    with (
        tempfile.TemporaryDirectory(dir=a.work) as work,
        concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool,
    ):
        futures = [
            pool.submit(compare, funk, monk, name, [*args, arg], stdin)
            for name, args, arg, stdin in runs
        ]
        built = [
            pool.submit(
                check_build,
                funk,
                monk,
                pathlib.Path(work) / str(i),
                corpus,
                item,
                build,
            )
            for i, (item, build) in enumerate(builds)
        ]
        for future in futures:
            found.extend(future.result())
        for future in built:
            more, n = future.result()
            found.extend(more)
            native += n
    for d in found:
        print(d)
    files = sum(1 for _, arg, _ in items if arg != "-")
    print(
        f"{files} files and {len(items) - files} reject texts, {len(runs) + len(builds)} "
        f"runs of each executable ({len(runs)} of fmt, verify and asm, {len(builds)} "
        f"builds) and {native} runs of each built executable: {len(found)} differences"
    )
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
