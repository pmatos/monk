"""A module's dialect set (ADR-2026-11-10-1306), on the shared cases of
`tests/dialects/dialect-set.cases`, and the dialect sets of nested
modules (ADR-2026-11-10-1510), on those of
`tests/dialects/nested-modules.cases`. `lean/KoanTest/DialectSet.lean`
reads both too, so the two validators agree on each of them. The port of
funk's `tests/dialect_set.rs`.

The cases run with the core and a test dialect named `toy`: the type
`toy.flag`, the ops `toy.flag` and `toy.test`, and `toy.note`, which
takes any attributes and gives nothing, so an attribute can name a
dialect.
"""

from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type, int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import Type
from monk_ir.ir.module import Module
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import OpShape, OpSpec, OpTypes, TypeCheck, TypeSpec
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from cases import Case, find_case, parse_or_fail, read_cases, shown

comptime CASES = "tests/dialects/dialect-set.cases"
"""The shared cases of the dialect set."""
comptime NESTED = "tests/dialects/nested-modules.cases"
"""The shared cases of nested modules."""


def is_flag(ty: Type) -> Bool:
    """Whether `ty` is `toy.flag`."""
    return ty.name == "toy.flag" and not ty.args


def flag_check(ty: Type) -> Optional[TypeCheck]:
    """`toy.flag`."""
    if is_flag(ty):
        return TypeCheck.valid()
    return None


def tag_ok(name: String, o: OpTypes) -> Bool:
    """Whether the op of the tagged dialect named `name` decodes at `o`."""
    if name == "toy.flag":
        return (
            len(o.attrs) == 0
            and len(o.operands) == 1
            and Bool(int_width(o.operands[0]))
            and len(o.results) == 1
            and is_flag(o.results[0])
        )
    if name == "toy.test":
        return (
            len(o.attrs) == 0
            and len(o.operands) == 1
            and is_flag(o.operands[0])
            and o.results == [int_type(1)]
        )
    return len(o.operands) == 0 and len(o.results) == 0


def tag_decode(name: String, op: OpTypes) raises -> OpShape:
    """An op of the tagged dialect, with its decoding as `tag_ok`."""
    if tag_ok(name, op):
        return OpShape()
    raise Error(String(name, " used at the wrong types"))


def pure(name: String, op: OpTypes) -> Effects:
    """Every op of the dialect is pure."""
    return Effects.pure()


def registry() -> Registry:
    """The core and the tagged dialect."""
    var r = core_registry()
    try:
        r.register(
            Dialect("toy")
            .depends_on(CORE_NAME)
            .with_types(TypeSpec(flag_check))
            .op(OpSpec("toy.flag", tag_decode, pure))
            .op(OpSpec("toy.test", tag_decode, pure))
            .op(OpSpec("toy.note", tag_decode, pure))
        )
    except e:
        abort(String("the tagged dialect registers: ", e))
    return r^


def cases() raises -> List[Case]:
    """The shared cases of the dialect set."""
    return read_cases(CASES)


def test_the_shared_cases_are_all_read() raises:
    var cs = cases()
    assert_equal(len(cs), 15)
    var accepted = 0
    for c in cs:
        if c.accept():
            accepted += 1
    assert_equal(accepted, 7)


def test_each_case_parses_prints_as_itself_and_gets_its_verdict() raises:
    var reg = registry()
    var all = cases()
    all.extend(read_cases(NESTED))
    for c in all:
        var m = parse_or_fail(c.text, reg, c.name)
        assert_equal(print_module(m), c.text, c.name)
        var ds = verify(m, reg)
        assert_equal(len(ds) == 0, c.accept(), String(c.name, ": ", shown(ds)))
        for d in ds:
            assert_true("dialect" in d.message, String(c.name, ": ", d))


def test_the_nested_cases_are_all_read() raises:
    var cs = read_cases(NESTED)
    assert_equal(len(cs), 8)
    var accepted = 0
    for c in cs:
        if c.accept():
            accepted += 1
    assert_equal(accepted, 3)


def test_a_nested_word_outside_its_set_names_its_function_and_dialect() raises:
    var reg = registry()
    var c = find_case(read_cases(NESTED), "nested-does-not-inherit-the-set")
    var ds = verify(parse_or_fail(c.text, reg, c.name), reg)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(
        ds[0].message,
        (
            "the function writes a word of the dialect toy, which the module's"
            " dialect set does not name"
        ),
    )
    assert_true(ds[0].func and ds[0].func.value() == "f", shown(ds))


def test_a_word_outside_the_set_names_its_function_and_dialect() raises:
    var reg = registry()
    var all = cases()
    var pairs: List[Tuple[String, String]] = [
        ("op-outside-the-set", "toy"),
        ("type-outside-the-set", "toy"),
        ("attribute-outside-the-set", "gpu"),
        ("nested-attribute-outside-the-set", "gpu"),
    ]
    for pair in pairs:
        var name = pair[0]
        var c = find_case(all, name)
        var ds = verify(parse_or_fail(c.text, reg, name), reg)
        assert_equal(len(ds), 1, String(name, ": ", shown(ds)))
        assert_equal(
            ds[0].message,
            String(
                "the function writes a word of the dialect ",
                pair[1],
                ", which the module's dialect set does not name",
            ),
            name,
        )
        assert_true(Bool(ds[0].func) and not ds[0].op, name)


def test_the_core_registry_knows_no_dialect_to_name() raises:
    var reg = core_registry()
    var m = parse_or_fail(
        (
            "dialects toy\n\nfunc @f() {\n^entry:\n  ret @0\n}\n\nlocs {\n "
            " @0 = unknown\n}\n"
        ),
        reg,
    )
    var ds = verify(m, reg)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(
        ds[0].message, "the dialect set names toy, which is not a known dialect"
    )


def test_a_built_module_prints_its_dialect_set_first() raises:
    var m = Module().dialect("toy").dialect("gpu")
    assert_equal(print_module(m), "dialects toy, gpu\n\nlocs {\n}\n")
    assert_equal(print_module(Module()), "locs {\n}\n")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
