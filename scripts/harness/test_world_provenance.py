"""Equal machine bytes need not carry the same pointer or allocation."""

import unittest
from dataclasses import replace

import ends
import native_ends
import world_observations
from world_final import Allocation, FinalRegions
from world_region import WorldRegion


class Projections(unittest.TestCase):
    def test_a_reply_into_a_freed_allocation_is_projected_as_poison(self):
        freed = WorldRegion(0, 0x1000, 1, 1, "heap", False, b"")
        live = replace(freed, live=True, units=b"\x00")
        reply = ("ptr", 0x1000, ["poison"])
        got = world_observations.check_reply(reply, "ptr(0, 0)", [freed], {})
        self.assertEqual(got, {"type": "ptr", "value": "ptr(0, 0)"})
        with self.assertRaises(ValueError):
            world_observations.check_reply(reply, "ptr(0, 0)", [live], {})

    def test_an_end_pointer_projects_into_its_allocation(self):
        region = WorldRegion(0, 0x1000, 4, 1, "heap", True, b"\x00" * 4)
        project = world_observations.project
        self.assertEqual(project(0, 0x1004, [region], {}), "ptr(0, 4)")
        self.assertEqual(project(0, 0x1005, [region], {}), "ptr(none, 4101)")

    def test_fragment_checks_the_physical_byte_in_its_forward_referenced_handle(self):
        report = """world-provenance 1
call 0 66
A ptr 00000000000000000000000000001000 0 0
H 0 0 1000 1 1 global 1 34
F 0 0 0 1 0 0
H 1 0 1234 1 1 global 1 07
response 0
post
H 0 0 1000 1 1 global 1 34
F 0 0 0 1 0 0
H 1 0 1234 1 1 global 1 07
end 0
"""
        trace, _ = world_observations.read(
            report, "answer", stopped=True, require_provenance=True
        )
        self.assertEqual(trace[0]["event"]["seen"], [["frag(0,1,0,0)"], ["0x7"]])
        for bad in (
            report.replace("global 1 34", "global 1 33"),
            report.replace("F 0 0 0 1", "F 0 0 0 2"),
            report.replace("1000 0 0\n", "1000\n"),
            report.removeprefix("world-provenance 1\n"),
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                world_observations.read(
                    bad, "answer", stopped=True, require_provenance=True
                )

    def test_a_completed_instrumented_run_requires_an_allocation_table(self):
        with self.assertRaisesRegex(ValueError, "missing final"):
            world_observations.read("world-provenance 1\nreturn 0 0\n", "")

    def test_scripted_numeric_write_erases_an_equal_pointer_fragment(self):
        before = WorldRegion(
            0, 0x1000, 1, 1, "heap", True, b"\0", ((0, "frag(0,0,0,0)"),)
        )
        action = {"kind": "store", "handle": 0, "offset": 0, "units": ["0x0"]}
        world_observations.check_actions(
            [before], [replace(before, fragments=())], [action], provenance=True
        )
        with self.assertRaisesRegex(ValueError, "provenance"):
            world_observations.check_actions(
                [before], [before], [action], provenance=True
            )


class Results(unittest.TestCase):
    def test_same_address_does_not_identify_a_pointer_with_another_offset(self):
        source = ends.End(memory=(ends.Alloc(0, 4, "global", 1, 1, True, ("0x07",)),))
        storage = native_ends.Global("@leaf", 0, 0x1000, b"\x07")
        region = Allocation(0, 0x1000, 1, 1, "global", True, None, b"", 0)
        observed = FinalRegions((), [region], {0: (0, 0x1000, 0, 1 << 64)})

        def compare(offset):
            return observed.refined(
                source, [f"ptr(4, {offset})"], [storage], [str(0x1000)], ["ptr"]
            )

        self.assertIsNone(compare(1 << 64))
        self.assertIsNotNone(compare(0))
        observed.results.clear()
        self.assertIsNotNone(compare(1 << 64))

    def test_a_world_run_reports_its_exported_globals(self):
        source = ends.End(
            memory=(ends.Alloc(0, 5, "global", 1, 1, True, ("0x07",)),),
            globals=(("@root", (0, 5)),),
        )
        region = Allocation(0, 0x1000, 1, 1, "global", True, None, b"", 0)
        observed = FinalRegions((), [region], {})
        root = native_ends.Global("@root", 0, 0x1000, b"\x07", exported=True)
        self.assertIsNone(observed.refined(source, [], [root], [], []))
        hidden = replace(root, exported=False)
        self.assertIn(
            "does not report exported global @root",
            observed.refined(source, [], [hidden], [], []),
        )
