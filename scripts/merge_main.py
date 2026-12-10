"""Resolve the mechanical conflicts of a merge of main, and repin stale fingerprints.

Usage: merge_main.py resolve
       merge_main.py fingerprints [LOG]

Most conflicts that a merge of `main` into a pull request meets are in lines
that a tool writes, not a person (docs/decisions/process-generated.md):

- `resolve`, run during `git merge origin/main` once git stops on conflicts.
  A conflict whose two sides differ only in `(fingerprint := "...")` values
  takes main's side: both are stale once both sides changed the Lean, and the
  `koan-spec` build names the new value. The files that
  `scripts/lean_imports.py` and `scripts/harness/coverage.py` write are
  written again. Then, if nothing else conflicts, so is `docs/adrs/INDEX.md`,
  by `scripts/adr_index.py`. Each file it resolves is staged. It lists the
  conflicts left, which are for a person.
- `fingerprints`, given the output of the `koan-spec` build (a file, or
  standard input), sets each stale pin that the build names to its new value,
  in the readable block or `moduleDocs` directive that holds it, and lists
  them. Each block it lists must still be read again against the Lean, as the
  pull request template asks: a new pin says the block was read, so this
  never replaces reading it.
"""

import argparse
import re
import subprocess
import sys
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import TextIO

FINGERPRINT = re.compile(r'\(fingerprint := "([^"]*)"\)')
SPEC_ROOT = "docs/spec/"
LEAN_IMPORTS = (
    "lean/Koan.lean",
    "lean/KoanTest.lean",
    "docs/spec/KoanSpec/ReadableDocs.lean",
)
COVERAGE_DIR = "docs/coverage/"
ADR_INDEX = "docs/adrs/INDEX.md"


def git(root: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True, text=True
    ).stdout


def unmerged(root: Path) -> list[str]:
    out = git(root, "diff", "--name-only", "--diff-filter=U", "-z")
    return sorted({f for f in out.split("\0") if f})


def same_but_fingerprints(ours: list[str], theirs: list[str]) -> bool:
    """Whether two sides differ, and only in the values of fingerprints."""
    if ours == theirs or len(ours) != len(theirs):
        return False
    blank = [FINGERPRINT.sub('(fingerprint := "")', line) for line in ours]
    return blank == [FINGERPRINT.sub('(fingerprint := "")', line) for line in theirs]


def take_main_fingerprints(text: str) -> tuple[str, int, int]:
    """Resolve the fingerprint-only conflicts of a file to main's side.

    Main is the side after `=======`: the one being merged in. Returns the new
    text, how many conflicts it resolved and how many it left.
    """
    lines = text.splitlines(keepends=True)
    out: list[str] = []
    resolved = left = 0
    i = 0
    while i < len(lines):
        if not lines[i].startswith("<<<<<<< "):
            out.append(lines[i])
            i += 1
            continue
        start = i
        ours: list[str] = []
        theirs: list[str] = []
        part = ours
        i += 1
        while i < len(lines) and not lines[i].startswith(">>>>>>> "):
            line = lines[i]
            if line.startswith("||||||| "):
                part = []  # The base of a diff3 conflict is not kept.
            elif line.rstrip("\r\n") == "=======":
                part = theirs
            else:
                part.append(line)
            i += 1
        if i == len(lines):  # No end marker: leave the rest as it is.
            out.extend(lines[start:])
            left += 1
            break
        if same_but_fingerprints(ours, theirs):
            out.extend(theirs)
            resolved += 1
        else:
            out.extend(lines[start : i + 1])
            left += 1
        i += 1
    return "".join(out), resolved, left


def run_tool(root: Path, args: Sequence[str], err: TextIO) -> bool:
    done = subprocess.run(
        [sys.executable, *args], cwd=root, capture_output=True, text=True, check=False
    )
    if done.returncode != 0:
        print(f"{' '.join(args)} failed:\n{done.stdout}{done.stderr}", file=err)
    return done.returncode == 0


def resolve(root: Path, out: TextIO, err: TextIO) -> int:
    files = unmerged(root)
    if not files:
        print("no conflicts to resolve", file=out)
        return 0
    staged: list[str] = []
    for f in files:
        if f in LEAN_IMPORTS or f.startswith(COVERAGE_DIR) or f == ADR_INDEX:
            continue
        path = root / f
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        new, resolved, left = take_main_fingerprints(text)
        if resolved:
            path.write_text(new, encoding="utf-8")
            print(f"{f}: took main's fingerprints in {resolved} conflict(s)", file=out)
        if resolved and not left:
            staged.append(f)
    if staged:
        git(root, "add", "--", *staged)
    if any(f in LEAN_IMPORTS for f in files) and run_tool(
        root, ["scripts/lean_imports.py", "--write"], err
    ):
        git(root, "add", "--", *LEAN_IMPORTS)
        print("wrote the Lean import lists again", file=out)
    coverage = [f for f in files if f.startswith(COVERAGE_DIR)]
    if coverage:
        # coverage.py exits 1 when a cell has no test, after writing.
        run_tool(root, ["scripts/harness/coverage.py", "--write"], err)
        texts = [
            (root / f).read_text(encoding="utf-8")
            for f in coverage
            if (root / f).exists()
        ]
        if not any("<<<<<<<" in t for t in texts):
            git(root, "add", "--", COVERAGE_DIR)
            print("wrote the coverage matrix again", file=out)
    rest = unmerged(root)
    if rest == [ADR_INDEX]:
        if run_tool(root, ["scripts/adr_index.py", "--write"], err):
            git(root, "add", "--", ADR_INDEX)
            print(f"wrote {ADR_INDEX} again", file=out)
        rest = unmerged(root)
    elif ADR_INDEX in rest:
        print(
            f"{ADR_INDEX}: resolve the other conflicts first, then run "
            "python3 scripts/merge_main.py resolve again",
            file=out,
        )
    if rest:
        print("Conflicts left for you to resolve:", file=out)
        for f in rest:
            print(f"  {f}", file=out)
        return 1
    print(
        "Every conflict is resolved. Build the spec and run "
        "scripts/merge_main.py fingerprints on its output if a pin is stale.",
        file=out,
    )
    return 0


READABLE = re.compile(
    r"(?P<file>[^\s:]+\.lean):(?P<line>\d+):\d+:(?: error:)? the Lean that this readable "
    r'block explains has changed: its fingerprint is now "(?P<now>[^"]*)", and the '
    r'block was checked against "(?P<old>[^"]*)"'
)
MODULE_DOCS = re.compile(
    r"the Lean under its module docs has changed: (?P<doc>[\w.]+) pins "
    r'"(?P<old>[^"]*)", and the fingerprint is now "(?P<now>[^"]*)"'
)


@dataclass(frozen=True)
class Stale:
    path: str  # From the repository's root.
    line: int | None  # 1-based; None for the moduleDocs directive.
    old: str
    now: str


def find(root: Path, reported: str) -> str | None:
    """The repository path of a file that the build names by a relative path."""
    parts = [p for p in Path(reported).parts if p not in (".", "/")]
    for prefix in (SPEC_ROOT, "lean/", ""):
        for start in range(len(parts)):
            candidate = prefix + "/".join(parts[start:])
            if (root / candidate).is_file():
                return candidate
    return None


def stale_pins(root: Path, log: str, err: TextIO) -> list[Stale]:
    found: list[Stale] = []
    for m in READABLE.finditer(log):
        path = find(root, m["file"])
        if path is None:
            print(f"cannot find {m['file']}", file=err)
            continue
        found.append(Stale(path, int(m["line"]), m["old"], m["now"]))
    for m in MODULE_DOCS.finditer(log):
        path = SPEC_ROOT + m["doc"].replace(".", "/") + ".lean"
        if not (root / path).is_file():
            print(f"cannot find the document {m['doc']} at {path}", file=err)
            continue
        found.append(Stale(path, None, m["old"], m["now"]))
    return list(dict.fromkeys(found))


def repin(root: Path, stale: Sequence[Stale], out: TextIO, err: TextIO) -> int:
    status = 0
    for s in stale:
        path = root / s.path
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        old = f'(fingerprint := "{s.old}")'
        new = f'(fingerprint := "{s.now}")'
        if s.line is not None:
            at = (
                [s.line - 1]
                if 0 < s.line <= len(lines) and old in lines[s.line - 1]
                else []
            )
        else:
            at = [
                i
                for i, l in enumerate(lines)
                if l.startswith(":::moduleDocs") and old in l
            ]
        if len(at) != 1:
            where = f"{s.path}:{s.line}" if s.line else f"{s.path} (moduleDocs)"
            print(f'{where}: no single pin of "{s.old}" to change', file=err)
            status = 1
            continue
        lines[at[0]] = lines[at[0]].replace(old, new)
        path.write_text("".join(lines), encoding="utf-8")
        kind = "readable block" if s.line is not None else "moduleDocs directive"
        print(
            f'{s.path}:{at[0] + 1}: {kind} pinned to "{s.now}": read it again '
            "against the Lean",
            file=out,
        )
    if not stale:
        print("the log names no stale fingerprint", file=out)
    return status


def main(argv: list[str]) -> int:
    p = argparse.ArgumentParser(prog="merge_main", description=__doc__.split("\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("resolve", help="resolve the mechanical conflicts of a merge")
    fp = sub.add_parser("fingerprints", help="repin what a koan-spec build calls stale")
    fp.add_argument(
        "log", nargs="?", help="the build's output; standard input if absent"
    )
    args = p.parse_args(argv)
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").strip())
    if args.cmd == "resolve":
        return resolve(root, sys.stdout, sys.stderr)
    log = Path(args.log).read_text(encoding="utf-8") if args.log else sys.stdin.read()
    return repin(root, stale_pins(root, log, sys.stderr), sys.stdout, sys.stderr)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
