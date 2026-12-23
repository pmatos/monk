"""The explorer against stand-in tools, so that each disagreement is planted."""

import json
import os
import stat
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path
from unittest import mock

import tools
from native_symbols import Executable

from explorer.toolchain import Toolchain

TEXT = "func @f(%a: i8) -> i8 {\n^entry:\n  ret %a @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
CALL = {"func": "@f", "args": ["1"], "fuel": 1000}
# `inf - inf`, whose result is any NaN (ADR-2026-11-16-1630).
FLOAT_TEXT = (
    "func @f(%a: f32, %b: f32) -> f32 {\n^entry:\n  %c = fsub %a, %b @0\n"
    "  ret %c @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
)
INF = "0x7f800000"
FLOAT_CALL = {"func": "@f", "args": [INF, INF], "fuel": 1000}
# x86's default NaN, and its bits as native code prints them, as an `i32`.
X86 = "0xffc00000"
X86_NATIVE = "-4194304"


# A stand-in `koan-ref` for `inf - inf`, which answers as the real one does:
# past the budget when it tries every NaN, the quiet NaN alone when `--nans`
# gives none, and also each NaN that `--nans` gives. It logs each run.
NAN_REF = """
import json, sys
if sys.argv[1] == "validate":
    print('{"verdict":"accepted","diagnostics":[]}')
    sys.exit(0)
with open(sys.argv[0] + ".log", "a") as log:
    log.write(json.dumps(sys.argv[1:]) + "\\n")
if "--nans" not in sys.argv:
    print('{"kind":"choice-budget-exceeded","budget":16}')
    sys.exit(0)
given = sys.argv[sys.argv.index("--nans") + 1]
nans = ["0x7fc00000"] + [v for v in given.split(",") if v]
found = [
    {"kind": "return", "values": [v], "trace": [], "escaped": [], "memory": []}
    for v in nans
]
print(json.dumps({"kind": "outcomes", "choices": 1, "outcomes": found, "complete": False}))
"""


def accepted(**extra) -> str:
    return json.dumps({"file": "x", "verdict": "accepted", "diagnostics": [], **extra})


class Stand(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.dir = Path(d.name)
        self.monk_script()
        self.lean_script()

    def script(self, name: str, body: str) -> str:
        path = self.dir / name
        path.write_text(f"#!{sys.executable}\n" + textwrap.dedent(body))
        path.chmod(path.stat().st_mode | stat.S_IEXEC)
        return str(path)

    def monk_script(
        self,
        verify=None,
        native='print(\'{"values":["2"],"memory":[]}\')',
        build=True,
        text=TEXT,
    ):
        verify = verify or accepted()
        reply = {
            "fmt": accepted(canonical=True, text=text),
            "verify": verify,
            "asm": accepted(text="f:\n\tret\n"),
        }
        self.monk = self.script(
            "monk",
            f"""
            import os, sys
            cmd = sys.argv[1]
            if cmd == "build":
                if not {build!r}:
                    print('{{"verdict":"unsupported","diagnostics":[{{"message":"not i7"}}]}}')
                    sys.exit(1)
                exe = sys.argv[sys.argv.index("-o") + 1]
                with open(exe, "w") as f:
                    f.write("#!" + sys.executable + "\\n" + {native!r} + "\\n")
                os.chmod(exe, 0o755)
                print('{{"verdict":"accepted","diagnostics":[]}}')
            else:
                print({reply!r}[cmd])
                sys.exit(0 if {verify!r} == {accepted()!r} or cmd != "verify" else 1)
            """,
        )

    def lean_script(self, validate=None, reprint=TEXT):
        validate = validate or accepted()
        self.lean = self.script(
            "koan-ref",
            f"""
            import sys
            cmd = sys.argv[1]
            if cmd == "validate":
                print({validate!r})
                sys.exit(0 if {validate!r} == {accepted()!r} else 1)
            if cmd == "fmt":
                sys.stdout.write({reprint!r})
            if cmd == "run":
                if "--exhaustive" in sys.argv:
                    print('{{"kind":"outcomes","choices":0,"outcomes":[{{"kind":"return","values":["2"],"trace":[],"escaped":[],"memory":[]}}]}}')
                elif "--seed" in sys.argv:
                    print('{{"kind":"return","values":["2"],"trace":[],"escaped":[],"memory":[],"choices":1,"sequence":["7"]}}')
                else:
                    print('{{"kind":"return","values":["2"],"trace":[],"escaped":[],"memory":[],"choices":0}}')
            """,
        )


def nans_given(stand: Stand) -> list[str]:
    """What `--nans` gave in each run of the stand-in `NAN_REF`, in order."""
    runs = [
        json.loads(line) for line in Path(stand.lean + ".log").read_text().splitlines()
    ]
    return [r[r.index("--nans") + 1] for r in runs]


def toolchain(stand: Stand) -> Toolchain:
    return Toolchain(stand.monk, stand.lean)


class AnalyzeTest(Stand):
    def test_agreeing_tools_report_every_pane(self):
        a = toolchain(self).analyze(TEXT)
        self.assertIs(a["agreement"]["agree"], True)
        self.assertEqual(a["monk"]["verdict"], "accepted")
        self.assertEqual(a["lean"]["verdict"], "accepted")
        self.assertEqual(a["roundTrip"]["status"], "same")
        self.assertEqual(a["assembly"]["text"], "f:\n\tret\n")
        self.assertEqual(a["functions"], [{"name": "@f", "params": ["i8"]}])

    def test_monk_and_lean_disagreeing_is_reported(self):
        rejected = json.dumps(
            {
                "verdict": "validation-error",
                "diagnostics": [{"kind": "validation", "message": "no"}],
            }
        )
        self.lean_script(validate=rejected)
        a = toolchain(self).analyze(TEXT)
        self.assertIs(a["agreement"]["agree"], False)
        self.assertIn("validation-error", a["agreement"]["why"])

    def test_lean_reprinting_other_bytes_is_reported(self):
        self.lean_script(reprint=TEXT + "\n")
        a = toolchain(self).analyze(TEXT)
        self.assertEqual(a["roundTrip"]["status"], "differs")
        self.assertEqual(a["roundTrip"]["monk"], TEXT)
        self.assertEqual(a["roundTrip"]["lean"], TEXT + "\n")

    def test_a_tool_that_gives_no_report_still_has_a_list_of_diagnostics(self):
        self.lean = self.script("koan-ref-silent", "pass\n")
        a = toolchain(self).analyze(TEXT)
        self.assertEqual(a["lean"]["verdict"], "tool-error")
        self.assertEqual(a["lean"]["diagnostics"], [])
        self.assertIsNone(a["agreement"]["agree"])

    def test_an_invalid_module_has_no_assembly(self):
        rejected = json.dumps(
            {
                "verdict": "parse-error",
                "diagnostics": [{"message": "no", "line": 1, "column": 1}],
            }
        )
        self.monk_script(verify=rejected)
        self.lean_script(validate=rejected)
        a = toolchain(self).analyze("nope")
        self.assertEqual(a["monk"]["verdict"], "parse-error")
        self.assertEqual(a["assembly"]["verdict"], "skipped")
        self.assertIs(a["agreement"]["agree"], True)


class RunTest(Stand):
    def test_each_mode_decodes(self):
        chain = toolchain(self)
        every = chain.run(TEXT, {**CALL, "mode": "exhaustive", "bits": 8})
        self.assertEqual(every["kind"], "outcomes")
        self.assertEqual(every["outcomes"][0]["values"], ["2"])
        one = chain.run(TEXT, {**CALL, "mode": "seed", "seed": 3})
        self.assertEqual(one["sequence"], ["7"])
        path = chain.run(TEXT, {**CALL, "mode": "scripted", "choices": []})
        self.assertEqual(path["outcome"]["kind"], "return")

    def test_a_whole_set_says_it_is_complete(self):
        every = toolchain(self).run(TEXT, {**CALL, "mode": "exhaustive", "bits": 8})
        self.assertIs(every["complete"], True)

    def test_exhaustive_mode_runs_koan_ref_as_the_harness_first_does(self):
        self.lean = self.script("koan-ref-nans", NAN_REF)
        got = toolchain(self).run(FLOAT_TEXT, {**FLOAT_CALL, "mode": "exhaustive"})
        self.assertEqual(got["kind"], "outcomes")
        self.assertIs(got["complete"], False)
        self.assertEqual([o["values"] for o in got["outcomes"]], [["0x7fc00000"]])
        self.assertEqual(nans_given(self), [""])

    def test_an_invalid_module_is_not_run(self):
        rejected = json.dumps({"verdict": "parse-error", "diagnostics": []})
        self.lean_script(validate=rejected)
        got = toolchain(self).run(TEXT, {**CALL, "mode": "seed", "seed": 1})
        self.assertEqual(got["kind"], "error")


# The stand-in build runs a script with no ELF data symbols.
@mock.patch.object(Executable, "exported", {})
class CompareTest(Stand):
    def test_a_native_result_in_the_set_refines(self):
        got = toolchain(self).compare(TEXT, CALL)
        self.assertEqual(got["status"], "passed")
        self.assertEqual(got["native"][0]["result"], {"values": ["2"]})

    def test_a_planted_wrong_native_result_does_not_refine(self):
        self.monk_script(native='print(\'{"values":["9"],"memory":[]}\')')
        got = toolchain(self).compare(TEXT, CALL)
        self.assertEqual(got["status"], "failed")
        self.assertIn("9", got["detail"])

    def test_a_native_nan_is_judged_on_the_nans_koan_ref_tries(self):
        self.lean = self.script("koan-ref-nans", NAN_REF)
        native = f'print(\'{{"values":["{X86_NATIVE}"],"memory":[]}}\')'
        self.monk_script(native=native, text=FLOAT_TEXT)
        got = toolchain(self).compare(FLOAT_TEXT, FLOAT_CALL)
        self.assertEqual(got["status"], "passed", got["detail"])
        self.assertIn(f"with native code's NaNs {X86}", got["detail"])
        self.assertEqual(nans_given(self), ["", X86])

    def test_a_module_the_backend_cannot_lower_says_why(self):
        self.monk_script(build=False)
        got = toolchain(self).compare(TEXT, CALL)
        self.assertEqual(got["status"], "unavailable")
        self.assertEqual(got["native"], [])
        self.assertIn("not i7", got["detail"])

    def test_the_budget_of_the_run_decides_whether_there_is_a_set(self):
        self.lean = self.script(
            "koan-ref-budget",
            """
            import sys
            if sys.argv[1] == "validate":
                print('{"verdict":"accepted","diagnostics":[]}')
            elif "--choice-bits" in sys.argv:
                print('{"kind":"outcomes","choices":32,"outcomes":[{"kind":"return","values":["2"],"trace":[],"escaped":[],"memory":[]}]}')
            else:
                print('{"kind":"choice-budget-exceeded","budget":16}')
            """,
        )
        self.assertEqual(toolchain(self).compare(TEXT, CALL)["status"], "invalid")
        got = toolchain(self).compare(TEXT, {**CALL, "bits": 32})
        self.assertEqual(got["status"], "passed")

    def test_a_reference_run_that_fails_is_not_called_a_refinement_failure(self):
        self.lean = self.script(
            "koan-ref-bad",
            """
            import sys
            if sys.argv[1] == "validate":
                print('{"verdict":"accepted","diagnostics":[]}')
            else:
                print("koan-ref: bad argument", file=sys.stderr)
                sys.exit(2)
            """,
        )
        got = toolchain(self).compare(TEXT, {**CALL, "args": ["nope"]})
        self.assertEqual(got["status"], "unavailable")
        self.assertIn("bad argument", got["detail"])

    def test_a_program_that_never_ends_is_stopped_and_reported(self):
        self.monk_script(native="import time; time.sleep(60)")
        with mock.patch.object(tools, "TIMEOUT", 1):
            got = toolchain(self).compare(TEXT, CALL)
        self.assertEqual(got["status"], "failed")
        self.assertIn("does not end within 1 seconds", got["detail"])

    def test_no_temporary_directory_is_left_behind(self):
        with (
            tempfile.TemporaryDirectory() as d,
            mock.patch.dict(os.environ, {"TMPDIR": d}),
        ):
            tempfile.tempdir = None
            self.addCleanup(setattr, tempfile, "tempdir", None)
            toolchain(self).compare(TEXT, CALL)
            self.assertEqual(os.listdir(d), [])
