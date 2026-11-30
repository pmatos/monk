"""Builds monk's tree from funk's (#1, stage 1): every file of funk-frozen
but the Rust, with funk's and fir's names renamed, and checks the result by
undoing it. Stage 1 ran it once; it stays as the record of how monk began.

Usage: port_tree.py FUNK_FROZEN_CHECKOUT OUTPUT_DIR

Outside lean/ and docs/spec/, it writes each #N of funk's as pmatos/funk#N.
Stage 1 then put #N back in the Lean, in docs/spec/ and in the Python
templates that generate Lean, so that those come across verbatim.
"""

import os
import re
import shutil
import sys

from funk_names import to_funk, to_monk

EXCLUDE_TOP = {
    "crates",
    "Cargo.toml",
    "Cargo.lock",
    "rust-toolchain.toml",
    "fuzz",
    "target",
}

# Links into funk's history keep pointing at funk.
KEEP_URL = re.compile(
    r"https://github\.com/pmatos/funk/(?:blob|issues|pull|tree|commit)/[^\s)\"'`>\]]*"
)
KEEP_WORDS = ["funk-frozen"]
# An issue or PR number of funk's, written #N.
ISSUE = re.compile(r"(?<![A-Za-z0-9_/&#$\{\\])#([0-9]{1,3})(?![A-Za-z0-9_])")
FUNK_ISSUE = re.compile(r"pmatos/funk#([0-9]{1,3})(?![A-Za-z0-9_])")


def protect(text):
    kept = []

    def hold(m):
        kept.append(m.group(0))
        return f"\x00{len(kept) - 1}\x00"

    text = KEEP_URL.sub(hold, text)
    for w in KEEP_WORDS:
        text = re.sub(re.escape(w), hold, text)
    return text, kept


def restore(text, kept):
    return re.sub(r"\x00([0-9]+)\x00", lambda m: kept[int(m.group(1))], text)


def forward(text):
    text, kept = protect(text)
    text = to_monk(text)
    text = ISSUE.sub(r"pmatos/funk#\1", text)
    return restore(text, kept)


def backward(text):
    text, kept = protect(text)
    text = FUNK_ISSUE.sub(r"#\1", text)
    text = to_funk(text)
    return restore(text, kept)


def files(root):
    for dirpath, dirnames, filenames in os.walk(root):
        rel = os.path.relpath(dirpath, root)
        if rel == ".":
            dirnames[:] = [d for d in dirnames if d not in EXCLUDE_TOP]
            filenames = [f for f in filenames if f not in EXCLUDE_TOP]
        for f in filenames:
            yield os.path.normpath(os.path.join(rel, f))


def read_text(path):
    with open(path, "rb") as fh:
        data = fh.read()
    if b"\x00" in data:
        return None
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return None


def main(src, dst):
    if os.path.exists(dst):
        shutil.rmtree(dst)
    bad = []
    for rel in files(src):
        new_rel = to_monk(rel)
        if to_funk(new_rel) != rel:
            bad.append(f"path does not undo: {rel} -> {new_rel}")
        s = os.path.join(src, rel)
        d = os.path.join(dst, new_rel)
        os.makedirs(os.path.dirname(d), exist_ok=True)
        text = read_text(s)
        if text is None:
            shutil.copy2(s, d)
            continue
        out = forward(text)
        if backward(out) != text:
            bad.append(f"text does not undo: {rel}")
        with open(d, "w", encoding="utf-8", newline="") as fh:
            fh.write(out)
        shutil.copymode(s, d)
    for b in bad:
        print(b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
