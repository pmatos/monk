"""The harness compares the same acts as Core.Event.IsRefinedBy and retains UB prefixes."""

import unittest
from copy import deepcopy

from ends import End
from refine import FAILED, INVALID, PASSED, RETURN, UB, Outcome, Returned, refines
from sets import judge_declared
from tools import read_outcome
from trace_events import act, difference, valid_trace


def val(x, ty="i8"):
    return {"type": ty, "value": x}


def observed(event, values=None, actions=None):
    return {
        "event": event,
        "answer": {"values": values or [], "actions": actions or []},
    }


LOAD = observed(
    {"kind": "volatile-load", "location": "poison", "memory": 0, "type": "i8"},
    [val("7")],
)
STORE = observed(
    {"kind": "volatile-store", "location": "ptr(1, 0)", "memory": 0, "value": val("7")}
)
CALL = observed(
    {
        "kind": "call",
        "callee": "f",
        "args": [val("poison")],
        "seen": [["0xda", "poison", "frag(0,1,-1,0)"]],
    },
    [val("ptr(1, -3)", "ptr")],
    [{"kind": "store", "handle": 1, "offset": 0, "units": ["0xda"]}],
)

ASM = observed(
    {
        "kind": "asm",
        "target": "host",
        "template": "io",
        "constraints": "=r,r",
        "clobbers": [],
        "effects": "effects(observable)",
        "results": ["i16"],
        "args": [val("poison")],
        "reads": [{"handle": 1, "units": ["poison", "0x7"]}],
    },
    [val("30", "i16")],
)
FAULT = {
    "event": {**ASM["event"], "results": [], "effects": "effects(may_ub, observable)"},
    "answer": {"ub": "trap"},
}


class Traces(unittest.TestCase):
    def test_projected_values_and_seen_units_refine_poison(self):
        actual = deepcopy(CALL)
        actual["event"]["seen"][0][1] = "0x0"
        actual["event"]["args"] = [val("-1")]
        self.assertIsNone(difference([CALL], [actual]))
        self.assertIn("event 1", difference([actual], [CALL]))
        actual["event"]["args"] = [val("1", "i16")]
        self.assertIn("event 1", difference([CALL], [actual]))
        actual = deepcopy(CALL)
        actual["event"]["seen"][0][2] = "frag(0,2,-1,0)"
        self.assertIn("event 1", difference([CALL], [actual]))

    def test_answers_and_the_order_of_acts_are_fixed(self):
        source = [STORE, LOAD]
        ref = Outcome(RETURN, ("7",), end=End(trace=tuple(source)))
        wrong = deepcopy(LOAD)
        wrong["answer"]["values"] = [val("6")]
        for actual in [
            [],
            [LOAD],
            [STORE],
            source + [LOAD],
            [LOAD, STORE],
            [STORE, wrong],
        ]:
            self.assertEqual(
                refines(ref, Returned(["7"], trace=actual), ["i8"]).status, FAILED
            )
        actual = deepcopy(source)
        actual[1]["event"]["location"] = "ptr(1, 0)"
        self.assertEqual(
            refines(ref, Returned(["7"], trace=actual), ["i8"]).status, PASSED
        )
        self.assertEqual(refines(ref, Returned(["7"]), ["i8"]).status, INVALID)
        changed = Returned(["7"], trace=actual).with_values(["8"])
        self.assertEqual(changed.trace, tuple(actual))

    def test_ub_only_allows_a_target_after_the_refined_prefix(self):
        for kind in (UB, "stuck", "fuel-exhausted"):
            o = read_outcome(
                {"kind": kind, "reason": "fault", "trace": [STORE]}, world=True
            )
            self.assertEqual(o.end.trace, (STORE,))
        ref = Outcome(UB, reason="fault", end=End(trace=(STORE,)))
        self.assertEqual(
            refines(ref, Returned((), trace=(LOAD, STORE)), ()).status, FAILED
        )
        self.assertEqual(
            refines(ref, Returned((), trace=(STORE, LOAD)), ()).status, INVALID
        )

    def test_callbacks_refine_nested_observations_at_a_fixed_schedule(self):
        nested = observed({"kind": "call", "callee": "audit", "args": [], "seen": []})
        request = {
            "callee": "cmp",
            "actions": [],
            "args": [val("4")],
            "trace": [nested],
            "returned": {"values": [val("poison")], "seen": [["poison"]]},
        }
        outer = {**CALL, "callbacks": [request, deepcopy(request)]}
        better = deepcopy(outer)
        better["callbacks"][0]["returned"] = {"values": [val("7")], "seen": [["0xda"]]}
        self.assertIsNone(difference([outer], [better]))
        missing = deepcopy(better)
        del missing["callbacks"][0]
        self.assertIsNotNone(difference([outer], [missing]))
        wrong = deepcopy(better)
        wrong["callbacks"][0]["args"] = [val("5")]
        self.assertIsNotNone(difference([outer], [wrong]))
        self.assertIsNotNone(difference([better], [outer]))
        suspended = deepcopy(outer)
        del suspended["answer"]
        suspended["callbacks"] = [suspended["callbacks"][0]]
        del suspended["callbacks"][0]["returned"]
        self.assertIsNone(difference([suspended], [better], prefix=True))
        self.assertFalse(act(suspended))
        for kind in ("ub", "fuel-exhausted", "stuck"):
            outcome = read_outcome(
                {"kind": kind, "reason": "stopped", "trace": [suspended]}, world=True
            )
            self.assertIsNotNone(outcome)
            self.assertEqual(outcome.end.trace, (suspended,))
            self.assertIsNone(
                read_outcome(
                    {"kind": kind, "reason": "stopped", "trace": [suspended, nested]},
                    world=True,
                )
            )

        suspended["callbacks"][0]["trace"][0]["event"]["callee"] = "other"
        self.assertIsNotNone(difference([suspended], [better], prefix=True))

    def test_assembly_and_faults_are_valid_inside_callback_traces(self):
        nested = deepcopy(ASM)
        request = {
            "callee": "cmp",
            "actions": [],
            "args": [val("4")],
            "trace": [nested],
            "returned": {"values": [val("7")], "seen": [[]]},
        }
        outer = {
            **CALL,
            "callbacks": [request],
            "answer": {"values": [], "actions": []},
        }
        self.assertTrue(act(outer))
        self.assertIsNone(difference([outer], [deepcopy(outer)]))
        fault_request = {
            **request,
            "trace": [nested, FAULT],
        }
        del fault_request["returned"]
        suspended = {**CALL, "callbacks": [fault_request]}
        del suspended["answer"]
        self.assertTrue(valid_trace([suspended], partial=True))
        self.assertFalse(act(suspended))

    def test_malformed_observations_cannot_pass_even_against_poison(self):
        for bad in [
            val("256"),
            val("3", "ptr"),
            val("poison", "typo"),
            val("poison", "i16777216"),
            val("ptr(00, 0)", "ptr"),
            val("ptr(none, -0)", "ptr"),
            val("poison", "float(8, 23)"),
            val("poison", "float(02, 3)"),
        ]:
            target = deepcopy(CALL)
            target["event"]["args"] = [bad]
            self.assertFalse(act(target))
        target = deepcopy(LOAD)
        target["event"]["memory"] = False
        self.assertFalse(act(target))
        target = deepcopy(STORE)
        target["answer"]["actions"] = [{"kind": "free", "handle": 0}]
        self.assertFalse(act(target))
        self.assertIsNone(
            read_outcome({"kind": UB, "reason": "x", "trace": [target]}, world=True)
        )

    def test_declared_results_can_have_multiple_distinct_traces(self):
        first = Outcome(RETURN, (), end=End(trace=(CALL,)))
        second = Outcome(RETURN, (), end=End(trace=(STORE,)))
        self.assertEqual(
            judge_declared(
                [], [first, second, first], Returned((), trace=(STORE,)), []
            ).status,
            PASSED,
        )

    def test_assembly_requests_refine_their_operands_and_reads(self):
        self.assertTrue(act(ASM) and act(FAULT))
        actual = deepcopy(ASM)
        actual["event"]["args"] = [val("7")]
        actual["event"]["reads"][0]["units"][0] = "0x1"
        self.assertIsNone(difference([ASM], [actual]))
        self.assertIn("event 1", difference([actual], [ASM]))
        actual = deepcopy(ASM)
        actual["event"]["template"] = "other"
        self.assertIn("event 1", difference([ASM], [actual]))
        self.assertIsNotNone(difference([FAULT], [ASM]))

    def test_an_assembly_answer_has_the_block_s_result_types(self):
        wrong = deepcopy(ASM)
        wrong["answer"]["values"] = [val("30")]
        self.assertFalse(act(wrong))
        self.assertFalse(act({**FAULT, "answer": {"ub": 1}}))
        self.assertFalse(act({**ASM, "answer": {"ub": "x", "values": []}}))
        self.assertFalse(act({**ASM, "answer": {"ub": "trap"}}))

    def test_a_fault_ends_a_trace_that_does_not_return(self):
        self.assertTrue(valid_trace([ASM, FAULT], partial=True))
        self.assertFalse(valid_trace([ASM, FAULT]))
        self.assertFalse(valid_trace([FAULT, ASM], partial=True))
