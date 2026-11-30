"""Tests of monk_ir.effects: the tests of funk's `effects.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.effects import Effects, MemSet


def these(ms: List[String]) -> MemSet:
    """The set of the memories `ms`."""
    return MemSet.these(ms.copy())


def test_sets_print_as_the_case_files_write_them() raises:
    assert_equal(String(Effects.pure()), "pure")
    assert_true(Effects() == Effects.pure())
    assert_equal(
        String(Effects.all()),
        "reads(*),writes(*),allocates(*),may-ub,may-poison,observable,control",
    )
    var e = Effects.pure()
    e.writes = these(["a", "b"])
    e.may_ub = True
    assert_equal(String(e), "writes(a+b),may-ub")
    assert_true(
        e.writes.has("b") and not e.writes.has("c") and not e.reads.has("a")
    )
    assert_true(MemSet.all().has("c"))


def test_joins_keep_every_effect_of_either_side() raises:
    assert_true(
        these(["b", "a"]).join(these(["a", "c"])) == these(["b", "a", "c"])
    )
    assert_true(these(["a"]).join(MemSet.all()) == MemSet.all())
    assert_true(MemSet.all().join(MemSet.none()) == MemSet.all())
    assert_true(these(["b", "a", "b"]).sorted() == these(["a", "b"]))
    var a = Effects.pure()
    a.reads = these(["m"])
    a.may_ub = True
    var b = Effects.pure()
    b.may_poison = True
    b.control = True
    var j = a.join(b)
    assert_equal(String(j), "reads(m),may-ub,may-poison,control")
    assert_equal(String(j.caller_view()), "reads(m),may-ub,may-poison")
    assert_true(Effects.pure().join(Effects.pure()) == Effects.pure())


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
