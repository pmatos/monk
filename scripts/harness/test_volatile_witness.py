"""The volatile witness: sites from nm, the tracer's evidence, and the trace."""

import unittest

from volatile_witness import Request, Site, Visit, requests, sites, visits, witnessed

NM = [
    "0000000000000108 a __monk_volatile_0_3_access",
    "0000000000000010 a __monk_volatile_0_4_access",
    "0000000000401000 t __monk_volatile_0_3_begin",
    "0000000000401003 t __monk_volatile_0_3_end",
    "0000000000401010 t __monk_volatile_0_4_begin",
    "0000000000401018 t __monk_volatile_0_4_end",
]
LOAD = {"event": {"kind": "volatile-load"}}
STORE = {"event": {"kind": "volatile-store"}}
CALL = {"event": {"kind": "call"}}


class Sites(unittest.TestCase):
    def test_each_site_has_its_labels_and_access(self):
        self.assertEqual(
            sites(NM),
            [
                Site((0, 3), 0x401000, 0x401003, 264),
                Site((0, 4), 0x401010, 0x401018, 16),
            ],
        )
        self.assertEqual(sites(NM)[0].line(), "0 3 401000 401003 264\n")

    def test_an_incomplete_site_is_refused(self):
        with self.assertRaisesRegex(ValueError, "incomplete"):
            sites(NM[1:])

    def test_an_invalid_access_is_refused(self):
        with self.assertRaisesRegex(ValueError, "invalid access"):
            sites(["0000000000000203 a __monk_volatile_0_3_access", *NM[2:4]])


class Evidence(unittest.TestCase):
    def test_visits_count_their_moves(self):
        lines = ["site 0 3 7ff0", "move 401003", "end 0 3", "site 0 4 7ff8", "end 0 4"]
        self.assertEqual(
            visits(lines), [Visit((0, 3), 0x7FF0, 1), Visit((0, 4), 0x7FF8, 0)]
        )

    def test_an_unfinished_visit_is_refused(self):
        with self.assertRaisesRegex(ValueError, "did not reach its end"):
            visits(["site 0 3 7ff0", "move 401003"])

    def test_requests_name_site_direction_address_and_size(self):
        self.assertEqual(requests(["0 3 1 7ff0 8"]), [Request((0, 3), 1, 0x7FF0, 8)])


class Witnessed(unittest.TestCase):
    def judge(self, trace, moves, size=8):
        physical = [Visit((0, 3), 0x7FF0, m) for m in moves]
        write = 1 if trace[0]["event"]["kind"] == "volatile-store" else 0
        observed = [Request((0, 3), write, 0x7FF0, size)] * len(moves)
        return witnessed(trace, physical, observed)

    def test_dropped_and_repeated_moves_change_the_trace(self):
        self.assertEqual(self.judge([STORE], [1]), [STORE])
        self.assertEqual(self.judge([STORE], [0]), [])
        self.assertEqual(self.judge([STORE], [2]), [STORE, STORE])

    def test_a_wide_value_moves_in_two_halves(self):
        self.assertEqual(self.judge([LOAD], [2], 16), [LOAD])
        with self.assertRaisesRegex(ValueError, "part of its value"):
            self.judge([LOAD], [3], 16)

    def test_the_watched_site_must_be_the_observed_one(self):
        with self.assertRaisesRegex(ValueError, "was watched as"):
            witnessed(
                [LOAD], [Visit((0, 4), 0x7FF0, 1)], [Request((0, 3), 0, 0x7FF0, 8)]
            )
        with self.assertRaisesRegex(ValueError, "other direction"):
            witnessed(
                [LOAD], [Visit((0, 3), 0x7FF0, 1)], [Request((0, 3), 1, 0x7FF0, 8)]
            )

    def test_every_act_and_visit_pair_up(self):
        with self.assertRaisesRegex(ValueError, "no watched site"):
            witnessed([LOAD], [], [])
        with self.assertRaisesRegex(ValueError, "no observed act"):
            witnessed([], [Visit((0, 3), 0x7FF0, 1)], [Request((0, 3), 0, 0x7FF0, 8)])

    def test_callback_traces_are_walked_in_execution_order(self):
        call = dict(CALL, callbacks=[{"trace": [STORE]}])
        trace = [call, LOAD]
        physical = [Visit((0, 3), 1, 0), Visit((0, 4), 2, 2)]
        observed = [Request((0, 3), 1, 1, 8), Request((0, 4), 0, 2, 8)]
        result = witnessed(trace, physical, observed)
        self.assertEqual(result[0]["callbacks"][0]["trace"], [])
        self.assertEqual(result[1:], [LOAD, LOAD])


if __name__ == "__main__":
    unittest.main()
