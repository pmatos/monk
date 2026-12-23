"""Tests of the run of generated programs: its counts and `koan-ref fmt`."""

import io
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest import mock

import corpus
import differential
import programs
import tools
from refine import FAILED, PASSED, Judgement
from report import Report


class Share(unittest.TestCase):
    def test_too_few_runs_compared_is_a_failure(self):
        t = programs.Tally(
            compared=10, interpreter_only={"its set of outcomes holds UB": 390}
        )
        self.assertIn("10 of 400", t.too_few_compared())

    def test_enough_runs_compared_passes(self):
        t = programs.Tally(compared=300, interpreter_only={"x": 100})
        self.assertIsNone(t.too_few_compared())

    def test_a_small_replay_has_no_floor(self):
        t = programs.Tally(compared=0, interpreter_only={"x": 3})
        self.assertIsNone(t.too_few_compared())

    def test_the_counts_name_each_reason(self):
        t = programs.Tally(
            compared=2, planted=1, scripted=4, interpreter_only={"a reason": 3}
        )
        self.assertIn("2 of 5 runs", t.show())
        self.assertIn("4 runs at a scripted world", t.show())
        self.assertIn("3: a reason", t.show())

    def test_the_counts_name_the_assembly_runs(self):
        t = programs.Tally(assembly=6)
        self.assertIn("6 assembly runs ended as stated", t.show())

    def test_the_counts_name_why_world_runs_are_not_built(self):
        t = programs.Tally(scripted=4, world_compared=1, world_unjudged={"a reason": 3})
        self.assertIn("1 of 4 runs at a scripted world compared", t.show())
        self.assertIn("not built: 3: a reason", t.show())


class Sidecar(unittest.TestCase):
    def parse(self, line):
        return programs.parse_runs(tomllib.loads(f"tests = [{line}]"), "m.koan")

    def test_a_generated_run_may_be_built_to_stay_defined(self):
        runs, problems = self.parse('{ func = "@f", defined = true }')
        self.assertEqual(problems, [])
        self.assertTrue(runs[0][1])

    def test_a_run_is_not_built_to_stay_defined_by_default(self):
        runs, _ = self.parse('{ func = "@f" }')
        self.assertFalse(runs[0][1])

    def test_the_corpus_has_no_such_key(self):
        data = tomllib.loads('tests = [{ func = "@f", defined = true }]')
        _, problems = corpus.parse_tests(data, "m.koan")
        self.assertIn("unknown key defined", problems[0])

    def test_defined_is_a_boolean(self):
        _, problems = self.parse('{ func = "@f", defined = 1 }')
        self.assertIn("defined is true or false", problems[0])

    def test_defined_does_not_go_with_expect(self):
        _, problems = self.parse('{ func = "@f", defined = true, expect = "ub" }')
        self.assertIn("defined goes with no expect", problems[0])

    def test_a_run_keeps_its_world_script(self):
        runs, problems = self.parse(
            '{ func = "@f", world = "answer 1", expect = ["1"] }'
        )
        self.assertEqual(problems, [])
        self.assertEqual(runs[0][0].world, "answer 1")


class WorldModule(unittest.TestCase):
    def test_a_world_module_names_its_seed(self):
        self.assertEqual(programs.SEED.fullmatch("program-7-world.koan").group(1), "7")

    def test_a_byvalue_module_names_its_seed(self):
        name = "program-7-byvalue.koan"
        self.assertEqual(programs.SEED.fullmatch(name).group(1), "7")

    def test_an_assembly_module_names_its_seed(self):
        self.assertEqual(programs.SEED.fullmatch("program-7-asm.koan").group(1), "7")

    def check(self, world_builder, judgement=PASSED, stated=PASSED):
        """Checks a world module whose one run states its result, and returns
        the harness, the tally and the native judge's mock."""
        harness = mock.Mock(monk="monk", koan_ref="koan-ref")
        harness.world_builder = world_builder
        harness.report = Report(io.StringIO())
        harness.accepted.return_value = True
        harness.interpreter_only.return_value = stated
        harness.images.return_value = {"answer": "an image"}
        tally, errors = programs.Tally(), []
        judged = differential.Evaluation(Judgement(judgement), "a detail")
        with tempfile.TemporaryDirectory() as d:
            koan = Path(d) / "program-3-world.koan"
            koan.write_text("func @f() {\n^entry:\n  ret @0\n}\n")
            koan.with_suffix(".toml").write_text(
                'tests = [{ func = "@f", world = "answer", expect = [] }]'
            )
            with (
                mock.patch.object(tools, "run", return_value=tools.Ran(0, "", "")),
                mock.patch.object(
                    differential, "evaluate", return_value=judged
                ) as evaluate,
            ):
                programs.check_program(harness, koan, tally, errors)
        self.assertEqual(errors, [])
        return harness, tally, evaluate

    def test_a_stated_world_run_is_judged_against_native_code(self):
        harness, tally, evaluate = self.check("builder")
        (module, _), _ = harness.images.call_args
        built = [t for t in module.tests if t.expect is None]
        self.assertEqual([(t.func, t.world) for t in built], [("@f", "answer")])
        test, _, _, runs = evaluate.call_args.args
        self.assertIsNone(test.expect)
        self.assertEqual(runs.exe, "an image")
        self.assertEqual((tally.scripted, tally.world_compared), (1, 1))
        self.assertEqual(harness.report.counts[PASSED], 2 + 1)

    def test_a_native_world_run_that_disagrees_fails(self):
        harness, tally, _ = self.check("builder", FAILED)
        self.assertEqual((tally.scripted, tally.world_compared), (1, 0))
        self.assertEqual(harness.report.counts[FAILED], 1)

    def test_a_world_run_that_koan_ref_does_not_end_as_stated_is_not_judged(self):
        _, tally, evaluate = self.check("builder", stated=FAILED)
        evaluate.assert_not_called()
        self.assertEqual((tally.scripted, tally.world_compared), (0, 0))
        self.assertEqual(tally.world_unjudged, {})

    def test_without_the_world_builder_no_run_is_built(self):
        harness, tally, evaluate = self.check(None)
        evaluate.assert_not_called()
        harness.build.assert_not_called()
        self.assertEqual((tally.planted, tally.scripted, tally.assembly), (0, 1, 0))
        self.assertEqual(tally.world_unjudged, {"the harness has no world builder": 1})

    def test_an_assembly_module_counts_its_runs_apart_and_is_not_built(self):
        harness = mock.Mock(monk="monk", koan_ref="koan-ref")
        harness.world_builder = "builder"
        harness.report = Report(io.StringIO())
        harness.accepted.return_value = True
        harness.interpreter_only.return_value = programs.PASSED
        tally, errors = programs.Tally(), []
        with tempfile.TemporaryDirectory() as d:
            koan = Path(d) / "program-3-asm.koan"
            koan.write_text('target "host"\n\nfunc @f() {\n^entry:\n  ret @0\n}\n')
            koan.with_suffix(".toml").write_text(
                'tests = [{ func = "@f", world = "answer", expect = [] }]'
            )
            with (
                mock.patch.object(tools, "run", return_value=tools.Ran(0, "", "")),
                mock.patch.object(differential, "evaluate") as evaluate,
            ):
                programs.check_program(harness, koan, tally, errors)
        self.assertEqual(errors, [])
        harness.build.assert_not_called()
        evaluate.assert_not_called()
        (module, _), _ = harness.images.call_args
        self.assertEqual([t for t in module.tests if t.expect is None], [])
        self.assertEqual((tally.planted, tally.scripted, tally.assembly), (0, 0, 1))
        self.assertEqual(tally.world_compared, 0)


class Fmt(unittest.TestCase):
    def test_a_text_that_parses_is_clean(self):
        self.assertIsNone(programs.fmt_problem(tools.Ran(0, "text\n", "")))

    def test_a_clean_exit_that_prints_nothing_is_a_failure(self):
        self.assertIn("prints nothing", programs.fmt_problem(tools.Ran(0, "", "")))

    def test_a_parse_error_at_a_position_is_clean(self):
        ran = tools.Ran(1, "", "/tmp/a.koan:3:4: parse error: unexpected token\n")
        self.assertIsNone(programs.fmt_problem(ran))

    def test_an_exit_of_1_with_no_position_is_a_failure(self):
        ran = tools.Ran(1, "", "uncaught exception: out of memory\n")
        self.assertIn("uncaught", programs.fmt_problem(ran))

    def test_a_signal_is_a_failure(self):
        self.assertIn("signal 11", programs.fmt_problem(tools.Ran(-11, "", "")))

    def test_a_timeout_is_a_failure(self):
        self.assertIn("does not end", programs.fmt_problem(tools.Ran(None, "", "")))

    def test_a_failing_random_text_names_its_seed_to_replay(self):
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "soup-7.koan").write_text("x")
            with mock.patch.object(tools, "run", return_value=tools.Ran(-11, "", "")):
                programs.check_texts("koan-ref", Path(d), Report(out))
        self.assertIn("scripts/check-random-programs.sh 7", out.getvalue())


if __name__ == "__main__":
    unittest.main()
