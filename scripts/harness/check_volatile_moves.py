"""Plant faults in the actual volatile moves and run the differential judgement.

Run from check-harness.sh with the ordinary binaries and the scripted builder.
The assembler wrapper operates only on the chosen fixture's generated module.
It keeps the entry object and all C observer helpers on their usual paths.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODULE = HERE.parents[1] / "tests/koan/canonical/volatile-observed.koan"
MOVE = re.compile(
    r"(?P<begin>^__monk_volatile_0_(?P<id>\d+)_begin:\n)"
    r"(?P<move>[^\n]+\n)(?P<end>__monk_volatile_0_(?P=id)_end:\n)",
    re.MULTILINE,
)
STORE = re.compile(
    r"^\t# store nonatomic volatile [^\n]+\n(?:(?!^\t#).)*?"
    r"\tcall\t__monk_world_volatile\n\taddq\t\$64, %rsp\n"
    # A provenance build follows the access with its shadow update.
    r"(?:(?!\t#)[^\n]*\n)*",
    re.MULTILINE | re.DOTALL,
)
MUTATIONS = {
    "drop-store": "trace event",
    "drop-load": "trace ends before",
    "double-store": "trace event",
    "double-load": "additional events",
    "wrong-store": "trace event",
    "reverse-stores": "trace event",
    "drop-operation": "did not consume the complete script",
    "double-operation": "missing scripted reply",
}


def mutate(text, mode):
    if mode in {"reverse-stores", "drop-operation", "double-operation"}:
        # The second function has two consecutive complete stores with the
        # same empty answer. Reordering them leaves the return untouched.
        ops = list(STORE.finditer(text))
        if len(ops) != 3 or ops[1].end() != ops[2].start():
            raise ValueError("the ordered fixture no longer has two adjacent stores")
        a, b = ops[1:]
        if mode == "reverse-stores":
            return text[: a.start()] + b[0] + a[0] + text[b.end() :]
        if mode == "drop-operation":
            return text[: a.start()] + text[a.end() :]
        # Repeat the very same labeled physical site and observer call.
        # The private loop counter keeps the SysV stack alignment intact.
        repeat = (
            "\tsubq\t$16, %rsp\n\tmovq\t$2, (%rsp)\n.Lrepeat_volatile:\n"
            + a[0]
            + "\tsubq\t$1, (%rsp)\n\tjne\t.Lrepeat_volatile\n\taddq\t$16, %rsp\n"
        )
        return text[: a.start()] + repeat + text[a.end() :]
    sites = list(MOVE.finditer(text))
    if len(sites) != 2:
        raise ValueError("the scalar fixture no longer has two single-move sites")
    action, kind = mode.split("-")
    site = sites[0 if kind == "store" else 1]
    expected = (
        "\tmovb\t%al, (%rcx)\n" if kind == "store" else "\tmovzbl\t(%rcx), %eax\n"
    )
    if site["move"] != expected:
        raise ValueError("the planted regression needs the scalar access instruction")
    replacement = {
        "drop": "",
        "double": expected * 2,
        "wrong": expected.replace("%al", "$99"),
    }
    return text[: site.start("move")] + replacement[action] + text[site.end("move") :]


def assemble(args):
    tool, mode, root, *argv = args
    for i, word in enumerate(argv):
        if word.endswith("/module.s"):
            # build_program may assemble the same module a second time with
            # private entry bindings. Pass those bindings through in argv.
            original = Path(word).read_text()
            if "__monk_volatile_" not in original:
                continue
            out = Path(root) / "mutant.s"
            out.write_text(mutate(original, mode))
            argv[i] = str(out)
    os.execv(tool, [tool, *argv])


def run(args):
    with tempfile.TemporaryDirectory() as name:
        tmp = Path(name)
        binary = tmp / "bin"
        mods = tmp / "corpus" / "canonical"
        generated = tmp / "generated"
        for directory in (binary, mods, generated):
            directory.mkdir(parents=True)
        # Like check_invalid, give the ordinary corpus runner one canonical
        # module, a generated copy and its required must-reject fixture.
        shutil.copytree(HERE / "fixtures/invalid/reject", mods.parent / "reject")
        shutil.copy(MODULE, generated)
        shutil.copy(MODULE, mods)
        shutil.copy(MODULE.with_suffix(".toml"), mods)
        args = [
            sys.executable,
            str(HERE / "main.py"),
            "--monk",
            args.monk,
            "--koan-ref",
            args.koan_ref,
            "--world-builder",
            args.world_builder,
            # The corpus holds one module, not the world mutations' fixtures.
            "--no-world-mutations",
            "--generated",
            str(generated),
            str(mods.parent),
        ]
        assembler = shutil.which("as")
        if assembler is None:
            raise OSError("the assembler is missing")
        hook = binary / "as"
        for mode, reason in {"": "", **MUTATIONS}.items():
            env = dict(os.environ)
            if mode:
                hook.write_text(
                    "#!/usr/bin/env python3\nimport os, sys\n"
                    f"os.execv({sys.executable!r}, [{sys.executable!r}, {__file__!r}, "
                    f"'--assemble', {assembler!r}, {mode!r}, {name!r}, *sys.argv[1:]])\n"
                )
                hook.chmod(0o755)
                env["PATH"] = str(binary) + os.pathsep + env["PATH"]
            ran = subprocess.run(
                args, check=False, capture_output=True, text=True, env=env, timeout=360
            )
            target = (
                "@ordered"
                if mode in {"reverse-stores", "drop-operation", "double-operation"}
                else "@test"
            )
            failures = [
                line
                for line in ran.stdout.splitlines()
                if line.startswith(("failed ", "invalid "))
            ]
            if mode:
                ok = (
                    ran.returncode == 1
                    and len(failures) == 1
                    and target in failures[0]
                    and reason in failures[0]
                )
                if ok and mode not in {"drop-operation", "double-operation"}:
                    values = '["3"]' if target == "@ordered" else '["7", "3"]'
                    ok = (
                        f"koan-ref returns {values}; native code returns {values}"
                        in failures[0]
                    )
            else:
                ok = ran.returncode == 0 and not failures
            if not ok:
                raise RuntimeError(f"{mode or 'baseline'}: {ran.stdout}\n{ran.stderr}")
            print(f"{mode or 'baseline'}: {failures[0] if failures else 'passed'}")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--assemble"]:
        assemble(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("--monk", "--koan-ref", "--world-builder"):
        parser.add_argument(flag, required=True)
    run(parser.parse_args())
