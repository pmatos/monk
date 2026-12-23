"""The round trips over well-formed modules that are not all valid (pmatos/funk#146):
`parse(print(m)) == m` and `print(parse(t)) == t` hold for every
well-formed module (ADR-2026-10-29-2014), not only for the valid ones that
`test_property.mojo` checks. The modules come from
`generate.wellformed`, and the tests check that they hold every shape that
validation rejects and the round trip must still cover. The port of funk's
`crates/funk-ir/tests/wellformed.rs`, whose `Shapes` is in
`wellformed_shapes.mojo`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.modules import Dialects, module
from monk_ir.generate.wellformed.shaper import TOY_OP, WELL_FORMED_MODULES
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from generated import all_ops, funcs
from wellformed_shapes import attr_kinds, generated, registry, shapes, show


def round_trips(seed: Int, m: Module, reg: Registry) raises:
    """Checks both round trips on `m`, with the registry `reg`."""
    var text = print_module(m)
    var back: Module
    try:
        back = parse(text, reg)
    except e:
        raise Error(String("seed ", seed, ": ", e, "\n", text))
    assert_true(back == m, String("seed ", seed, "\n", text))
    assert_equal(print_module(back), text, String("seed ", seed))


def test_well_formed_modules_round_trip() raises:
    var core = core_registry()
    var both = registry()
    var ms = generated(Dialects.CORE)
    for seed in range(len(ms)):
        round_trips(seed, ms[seed], core)
        round_trips(seed, ms[seed], both)
    ms = generated(Dialects.CORE_AND_TOY)
    for seed in range(len(ms)):
        round_trips(seed, ms[seed], both)


def test_the_generator_is_deterministic_and_keeps_core_modules_core() raises:
    var ms = generated(Dialects.CORE)
    for seed in range(100):
        var rng = Rng(UInt64(seed))
        var again = module(rng, Dialects.CORE)
        assert_true(ms[seed] == again, String("seed ", seed))
        for f in funcs(ms[seed]):
            for op in all_ops(f):
                assert_true(op.name != TOY_OP, String("seed ", seed))


def test_the_generator_covers_what_validation_rejects() raises:
    """Each shape is in at least a tenth of the modules, and nearly every
    module is one that validation rejects. Toy ops, and so string and
    applied attributes, and the toy type of declarations are only in the
    modules that may hold them."""
    var tenth = Int(WELL_FORMED_MODULES) // 10
    var both: List[Dialects] = [Dialects.CORE, Dialects.CORE_AND_TOY]
    for dialects in both:
        var n = shapes(dialects)
        var toy = dialects == Dialects.CORE_AND_TOY
        var shown = String(dialects, ":\n", show(n))
        var common: List[String] = [
            "core_regions",
            "kinded_regions",
            "nested_regions",
            "fused_none",
            "fused_one",
            "unreachable",
            "undefined_labels",
            "undefined_args",
            "undefined_callees",
            "broken_tables",
            "missing_locs",
            "nested_modules",
            "dialect_items",
            "aggregates",
            "float_fields",
            "field_addrs",
            "indexed_field_addrs",
            "field_addrs_of_layouts",
            "chained_field_addrs",
            "field_addrs_in_regions",
            "nested_field_addrs",
            "globals",
            "global_addrs",
            "global_addrs_of_globals",
            "nested_global_addrs",
            "func_addrs_of_funcs",
            "nested_func_addrs",
            "func_addrs_of_externs",
            "calls_through_externs",
            "externs",
            "externs_of_declared_memories",
            "externs_of_undeclared_memories",
        ]
        assert_true(n["modules_in_modules"] > 0, shown)
        assert_true(n["nested_externs"] > 0, shown)
        # A set names `toy` in about one table of eight, so a declaration
        # of the toy type there is rare, but it must be made.
        var in_set = n["externs_of_toy_types_in_set"]
        assert_true(in_set > 0 if toy else in_set == 0, shown)
        for k in common:
            assert_true(n[k] >= tenth, String(k, "\n", shown))
        var toy_only: List[String] = [
            "toy_regions",
            "strings",
            "applied",
            "applied_to_none",
            "externs_outside_the_set",
        ]
        for k in toy_only:
            if toy:
                assert_true(n[k] >= tenth, String(k, "\n", shown))
            else:
                assert_true(n[k] == 0, String(k, "\n", shown))
        assert_true(n["rejected"] >= tenth * 9, shown)


def test_only_a_call_indirect_signature_is_left_out_of_the_toy_counts() raises:
    var i8: List[Attr] = [Attr.word("i8")]
    var none = List[Attr]()
    var signed = (
        Op("call_indirect", LocRef(0))
        .attr(Attr.app("params", i8))
        .attr(Attr.app("results", none))
    )
    var k = attr_kinds(signed)
    assert_true(not k[0] and not k[1] and not k[2])
    var extra = signed.copy().attr(Attr.app("toy", i8))
    assert_true(attr_kinds(extra)[1])
    var swapped = (
        Op("call_indirect", LocRef(0))
        .attr(Attr.app("results", none))
        .attr(Attr.app("params", i8))
    )
    assert_true(attr_kinds(swapped)[1] and attr_kinds(swapped)[2])
    var other = Op("call", LocRef(0)).attr(Attr.app("params", i8))
    assert_true(attr_kinds(other)[1])


def test_only_the_core_memory_ops_own_applied_attributes_are_left_out() raises:
    var one: List[Attr] = [Attr.int(1)]
    var align = Attr.app("align", one)
    var alloca = (
        Op("alloca", LocRef(0))
        .attr(Attr.word("stack"))
        .attr(Attr.app("ptr", one))
        .attr(align.copy())
    )
    assert_true(not attr_kinds(alloca)[1])
    var load = (
        Op("load", LocRef(0)).attr(Attr.word("nonatomic")).attr(align.copy())
    )
    assert_true(not attr_kinds(load)[1])
    assert_true(attr_kinds(alloca.copy().attr(Attr.app("toy", one)))[1])
    var elsewhere = Op("alloca", LocRef(0)).attr(Attr.app("ptr", one))
    assert_true(attr_kinds(elsewhere)[1])
    assert_true(attr_kinds(Op("add", LocRef(0)).attr(align^))[1])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
