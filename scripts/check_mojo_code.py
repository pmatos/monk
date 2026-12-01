"""Checks monk's Mojo code for placeholders and for unsafe code, as the human
ruled on 2026-11-30 (pmatos/monk#1).

Usage: python3 -I scripts/check_mojo_code.py placeholders|unsafe [FILE...]

With no FILE, it checks every tracked .mojo file under src/ and tests/.

placeholders rejects:
  - an abort or a raise whose line says TODO or "not implemented";
  - a function whose body, after its docstring, is only `...` or `pass`,
    except a method that a trait declares;
  - a debug print: print() or breakpoint() in src/, where monk writes
    through monk.streams.

unsafe rejects every word that names unsafe code: any word holding
"unsafe", the any and untracked origins, external_call, MLIR, rebind and
manual allocation. In src/monk_sys/libc.mojo, the one module that wraps libc,
external_call and unsafe_ptr are allowed, and each external_call needs a
comment that starts with "# Safe:" on the lines just above it.

Comments and string literals are blanked before the words are read.
"""

import re
import subprocess
import sys
from pathlib import Path

USAGE = "Usage: python3 -I scripts/check_mojo_code.py placeholders|unsafe [FILE...]"
LIBC = "src/monk_sys/libc.mojo"
LIBC_ALLOWED = {"external_call", "unsafe_ptr"}
UNSAFE_WORD = re.compile(
    r"\b(\w*[Uu]nsafe\w*|\w*AnyOrigin|\w*UntrackedOrigin|external_call|"
    r"__mlir\w*|rebind|alloc|dealloc|Allocation|ThinAllocation)\b"
)
PLACEHOLDER_TEXT = re.compile(r"TODO|not implemented", re.IGNORECASE)
RAISING = re.compile(r"\b(abort|raise)\b")
DEBUG = re.compile(r"\b(print|breakpoint)\s*\(")
DEF = re.compile(r"^(\s*)def\s")
TRAIT = re.compile(r"^(\s*)trait\s")


def blank(src: str) -> str:
    """`src` with comments and string literals replaced by spaces, keeping
    every line break and column."""
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c == "#":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif src.startswith('"""', i) or src.startswith("'''", i):
            q = src[i : i + 3]
            j = src.find(q, i + 3)
            j = n if j < 0 else j + 3
            out.append(re.sub(r"[^\n]", " ", src[i:j]))
            i = j
        elif c in "\"'":
            j = i + 1
            while j < n and src[j] not in (c, "\n"):
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(re.sub(r"[^\n]", " ", src[i:j]))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def indent(line: str) -> int:
    return len(line) - len(line.lstrip())


def empty_bodies(code: list[str]) -> list[int]:
    """The 1-based lines of the functions, outside a trait, whose body is
    only `...` or `pass`. `code` is the blanked source, by line, so a
    docstring is a blank line."""
    found, traits = [], []
    i = 0
    while i < len(code):
        line = code[i]
        if line.strip():
            while traits and indent(line) <= traits[-1]:
                traits.pop()
        if m := TRAIT.match(line):
            traits.append(len(m.group(1)))
        m = DEF.match(line)
        if not m or traits:
            i += 1
            continue
        start, depth, j = i, 0, i
        while j < len(code):
            depth += code[j].count("(") + code[j].count("[")
            depth -= code[j].count(")") + code[j].count("]")
            if depth <= 0 and code[j].rstrip().endswith(":"):
                break
            if depth <= 0 and ":" in code[j] and code[j].split(":")[-1].strip():
                break
            j += 1
        head_end = code[j] if j < len(code) else ""
        tail = head_end.rsplit(":", 1)[-1].strip() if ":" in head_end else ""
        if tail:
            body = [tail]
        else:
            body, k = [], j + 1
            while k < len(code) and (
                not code[k].strip() or indent(code[k]) > len(m.group(1))
            ):
                if code[k].strip():
                    body.append(code[k].strip())
                k += 1
        if body in (["..."], ["pass"]):
            found.append(start + 1)
        i = j + 1
    return found


def placeholders(path: str, src: str) -> list[str]:
    raw = src.splitlines()
    code = blank(src).splitlines()
    out = []
    for n, (line, kept) in enumerate(zip(raw, code), 1):
        if RAISING.search(kept) and PLACEHOLDER_TEXT.search(line):
            out.append(f"{path}:{n}: a placeholder abort or raise")
        if path.startswith("src/") and DEBUG.search(kept):
            out.append(f"{path}:{n}: a debug print; write through monk.streams")
    for n in empty_bodies(code):
        out.append(f"{path}:{n}: a function whose body is only ... or pass")
    return out


def unsafe(path: str, src: str) -> list[str]:
    raw = src.splitlines()
    code = blank(src).splitlines()
    out = []
    for n, kept in enumerate(code, 1):
        for m in UNSAFE_WORD.finditer(kept):
            word = m.group(1)
            if path == LIBC and word in LIBC_ALLOWED:
                is_call = word == "external_call"
                imported = kept.lstrip().startswith("from ")
                if is_call and not imported and not safe_comment(raw, n - 1):
                    out.append(f'{path}:{n}: external_call without a "# Safe:" comment')
                continue
            out.append(f"{path}:{n}: unsafe code: {word}")
    return out


def safe_comment(raw: list[str], at: int) -> bool:
    """Whether one of the comment lines just above line `at` (0-based)
    starts with "# Safe:"."""
    k = at - 1
    while k >= 0 and raw[k].lstrip().startswith("#"):
        if raw[k].lstrip().startswith("# Safe:"):
            return True
        k -= 1
    return False


CHECKS = {"placeholders": placeholders, "unsafe": unsafe}


def tracked() -> list[str]:
    out = subprocess.run(
        ["git", "ls-files", "--", "src/*.mojo", "tests/*.mojo"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    return [p for p in out.splitlines() if p]


def main(argv: list[str]) -> int:
    if not argv or argv[0] not in CHECKS:
        print(USAGE, file=sys.stderr)
        return 2
    check = CHECKS[argv[0]]
    files = [f for f in argv[1:] if f.endswith(".mojo")] or tracked()
    problems = []
    for f in files:
        problems += check(f, Path(f).read_text(encoding="utf-8"))
    for p in problems:
        print(p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
