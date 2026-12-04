"""The process adapter preserves commands, decoding and native-only limits."""

import os
import unittest
from pathlib import Path as FilePath
from unittest.mock import patch

import tools
from corpus import Test, parse_tests
from execution import ProcessRuns
from sets import BudgetExceeded, Outcomes, Path

TEST = Test("m.koan", "@f", args=("poison",), fuel=99)
# What `koan-ref run --world` adds to a return: its empty end.
END = '"trace":[],"escaped":[],"memory":[]'
WORLD = ["--world", os.devnull]


class Execution(unittest.TestCase):
    def setUp(self):
        self.runs = ProcessRuns(
            "koan-ref", FilePath("m.koan"), TEST, tools.Executable(FilePath("exe"))
        )

    def test_exhaustive_uses_given_arguments_and_decodes_the_budget(self):
        with patch.object(
            tools,
            "run",
            return_value=tools.Ran(
                0, '{"kind":"choice-budget-exceeded","budget":16}\n', ""
            ),
        ) as run:
            self.assertEqual(self.runs.exhaustive(("0",)), BudgetExceeded(16))
        run.assert_called_once_with(
            ["koan-ref", "run", "--fuel", "99", "--exhaustive", *WORLD]
            + ["--", "m.koan", "@f", "0"]
        )

    def test_exhaustive_passes_the_nans_it_is_given(self):
        out = '{"kind":"choice-budget-exceeded","budget":16}\n'
        with patch.object(tools, "run", return_value=tools.Ran(0, out, "")) as run:
            self.runs.exhaustive(("0",), ())
            self.runs.exhaustive(("0",), ("0xffc00000", "0x7fc00001"))
        mode = ["koan-ref", "run", "--fuel", "99", "--exhaustive", "--nans"]
        tail = [*WORLD, "--", "m.koan", "@f", "0"]
        self.assertEqual(run.call_args_list[0].args[0], mode + [""] + tail)
        self.assertEqual(
            run.call_args_list[1].args[0], mode + ["0xffc00000,0x7fc00001"] + tail
        )

    def test_scripted_distinguishes_omitted_and_explicit_empty_choices(self):
        out = '{"kind":"return","values":["7"],' + END + ',"choices":0}\n'
        with patch.object(tools, "run", return_value=tools.Ran(0, out, "")) as run:
            self.assertIsInstance(self.runs.scripted(TEST.args, None), Path)
            self.assertIsInstance(self.runs.scripted(TEST.args, ()), Path)
        base = ["koan-ref", "run", "--fuel", "99"]
        tail = [*WORLD, "--", "m.koan", "@f", "poison"]
        self.assertEqual(run.call_args_list[0].args[0], base + tail)
        self.assertEqual(run.call_args_list[1].args[0], base + ["--choices", ""] + tail)

    def test_a_return_without_its_end_is_no_report(self):
        out = '{"kind":"return","values":["7"],"choices":0}\n'
        with patch.object(tools, "run", return_value=tools.Ran(0, out, "")):
            self.assertIn("prints", self.runs.scripted(TEST.args, None))

    def test_a_sidecar_supplies_the_same_world_for_every_choice_mode(self):
        script = "answer ptr(0,0)\nalloc 0 1 1\nanswer 7"
        [test], errors = parse_tests(
            {"tests": [{"func": "@f", "world": script}]}, "m.koan"
        )
        self.assertEqual(errors, [])
        runs = ProcessRuns("koan-ref", FilePath("m.koan"), test, "is not built")
        files = []

        def observe(cmd):
            path = FilePath(cmd[cmd.index("--world") + 1])
            files.append(path)
            self.assertEqual(path.read_bytes(), script.encode())
            return tools.Ran(2, "", "test response")

        with patch.object(tools, "run", side_effect=observe):
            runs.scripted((), ())
            runs.exhaustive(())
            runs.sampled((), 17)
        self.assertEqual(len(files), 3)
        self.assertTrue(all(not path.exists() for path in files))

    def test_a_sidecar_world_is_text(self):
        found, errors = parse_tests({"tests": [{"func": "@f", "world": []}]}, "m.koan")
        self.assertEqual(found, [])
        self.assertEqual(
            errors, ["test 1: world is a string containing a koan-ref world script"]
        )

    def test_a_kernel_s_work_item_goes_before_the_mode(self):
        test = Test(
            "m.koan", "@d::@k", expect=(), work_item=(("group_size", (4, 1, 1)),)
        )
        runs = ProcessRuns("koan-ref", FilePath("m.koan"), test, "is not built")
        out = '{"kind":"return","values":[],' + END + ',"choices":0}\n'
        with patch.object(tools, "run", return_value=tools.Ran(0, out, "")) as run:
            self.assertIsInstance(runs.scripted((), None), Path)
        run.assert_called_once_with(
            [
                "koan-ref",
                "run",
                "--fuel",
                "1000000",
                "--work-group-size",
                "4,1,1",
                *WORLD,
                "--",
                "m.koan",
                "@d::@k",
            ]
        )

    def test_sampled_passes_seed_and_decodes_its_sequence(self):
        out = (
            '{"kind":"return","values":["7"],' + END + ',"choices":1,"sequence":["3"]}'
        )
        response = tools.Ran(0, out + "\n", "")
        with patch.object(tools, "run", return_value=response) as run:
            self.assertEqual(self.runs.sampled(TEST.args, 9).sequence, ("3",))
        run.assert_called_once_with(
            [
                "koan-ref",
                "run",
                "--fuel",
                "99",
                "--seed",
                "9",
                *WORLD,
                "--",
                "m.koan",
                "@f",
                "poison",
            ]
        )

    def test_exhaustive_decodes_outcomes_and_scripted_rejects_bad_json(self):
        response = tools.Ran(
            0,
            '{"kind":"outcomes","choices":0,"outcomes":[{"kind":"return","values":[],'
            + END
            + "}]}\n",
            "",
        )
        with patch.object(tools, "run", return_value=response):
            self.assertIsInstance(self.runs.exhaustive(()), Outcomes)
        with patch.object(tools, "run", return_value=tools.Ran(0, "bad JSON\n", "")):
            self.assertIn("not one JSON report", self.runs.scripted((), None))

    def test_native_uses_the_limited_runner_and_strict_decoder(self):
        out = '{"values":["7"],"memory":[]}\n'
        with patch.object(
            tools, "run_native", return_value=tools.Ran(0, out, "")
        ) as run:
            native = self.runs.native(("0",))
            self.assertEqual(native, ("7",))
            self.assertIs(native.executable, self.runs.exe)
        run.assert_called_once_with(["exe", "--memory", "@f", "0"])
        with patch.object(
            tools, "run_native", return_value=tools.Ran(0, out, "unexpected error\n")
        ):
            self.assertIn("unexpected error", self.runs.native(("0",)))
        with patch.object(
            tools, "run_native", return_value=tools.Ran(0, '{"values":["7"]}\n', "")
        ):
            self.assertIn("prints", self.runs.native(("0",)))

    def test_unavailable_executable_is_exposed_without_starting_a_process(self):
        runs = ProcessRuns("koan-ref", FilePath("m.koan"), TEST, "is not built: failed")
        self.assertEqual(runs.unavailable, "is not built: failed")
        self.assertIsNone(self.runs.unavailable)

    def test_process_start_errors_propagate(self):
        with (
            patch.object(tools, "run", side_effect=OSError("missing koan-ref")),
            self.assertRaisesRegex(OSError, "missing koan-ref"),
        ):
            self.runs.exhaustive(TEST.args)


if __name__ == "__main__":
    unittest.main()
