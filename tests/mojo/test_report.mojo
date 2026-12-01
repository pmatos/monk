"""The test of funk's `crates/funk/src/report.rs`: locations resolve
through the table in time linear in its size."""

from std.testing import TestSuite, assert_true
from std.time import perf_counter_ns

from monk_ir.ir.location import LocRef, LocTable, Location
from monk_ir.verify.diagnostic import Diagnostic

from monk.report import Kind, Problem, located


def at(r: UInt32) -> Diagnostic:
    """A diagnostic at the location reference `r`."""
    return Diagnostic("m", None, None, None, Optional(LocRef(r)))


def shown(p: Problem) -> Optional[String]:
    """The printed location of a located problem."""
    match p:
        case .located(l):
            return l.shown.copy()
        case _:
            return None


def is_located(p: Problem) -> Bool:
    """Whether `p` is a problem at an IR location."""
    match p:
        case .located(_):
            return True
        case _:
            return False


def test_locations_resolve_in_time_linear_in_the_table() raises:
    var n = 100_000
    var locs = LocTable()
    for _ in range(n):
        _ = locs.push(Location.unknown())
    _ = locs.insert(LocRef(7), Location.name("second"))
    var ds = List[Diagnostic]()
    for _ in range(n):
        ds.append(at(4_000_000_000))
    ds.append(at(7))
    var start = perf_counter_ns()
    var ps = located(Kind.validation, ds, locs)
    var secs = (perf_counter_ns() - start) // 1_000_000_000
    assert_true(is_located(ps[0]) and not shown(ps[0]))
    assert_true(
        is_located(ps[n]) and shown(ps[n]) == Optional(String("unknown"))
    )
    assert_true(secs < 5, String("took ", secs, " s"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
