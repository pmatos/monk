"""Rules that no text can break, because the parser would reject the text,
checked on IR built with the builder: the IR can hold what a pass makes,
ill-typed ops included. The port of funk's
`crates/funk-ir/tests/verify_builder.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Block, Op, Region
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.registry.errors import rust_debug
from monk_ir.verify.diagnostic import Diagnostic
from monk_ir.verify.module import verify
from koan_checks import shown

comptime L = LocRef(0)
"""The location of every op: `@0`, `unknown`."""


def module(var f: Func) -> Module:
    """A module of `f` whose location table has `@0`."""
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^)


def check(var f: Func) -> List[Diagnostic]:
    """The diagnostics of the module of `f`."""
    return verify(module(f^), core_registry())


def rejects(var f: Func, needle: String) raises -> List[Diagnostic]:
    """Asserts that a diagnostic of `f` holds `needle`."""
    var ds = check(f^)
    for d in ds:
        if needle in d.message:
            return ds^
    raise Error(String("expected ", rust_debug(needle), ", got\n", shown(ds)))


def with_ops(var ops: List[Op]) -> Func:
    """`@f(%a: i32, %b: i64) -> i32` with `ops` and then `ret %a`."""
    var b = Block("entry")
    for op in ops:
        b = b^.op(op.copy())
    return (
        Func("f")
        .param("a", int_type(32))
        .param("b", int_type(64))
        .result(int_type(32))
        .block(b^.op(Op("ret", L).operand("a")))
    )


def test_a_function_body_is_a_region_of_the_core_kind() raises:
    var f = with_ops(List[Op]())
    f.body.kind = Optional(String("toy.graph"))
    var ds = rejects(f^, "the function's body is a region of kind toy.graph")
    assert_equal(len(ds), 1, shown(ds))


def test_a_well_built_function_is_valid() raises:
    var add = Op("add", L).operand("a").operand("a").result("c", int_type(32))
    var ds = check(with_ops([add^]))
    assert_equal(len(ds), 0, shown(ds))


def test_operand_and_result_types_must_match_the_registration() raises:
    var mixed = Op("add", L).operand("a").operand("b").result("c", int_type(32))
    var ds = rejects(
        with_ops([mixed^]), "op add does not match its registration"
    )
    assert_true(
        ds[0].block == Optional(String("entry"))
        and ds[0].op == Optional(0)
        and ds[0].loc == Optional(L),
        shown(ds),
    )
    var result = (
        Op("add", L).operand("a").operand("a").result("c", int_type(64))
    )
    _ = rejects(with_ops([result^]), "op add does not match its registration")
    var wide = Op("const", L).attr(Attr.int(300)).result("c", int_type(8))
    _ = rejects(with_ops([wide^]), "the constant 300 does not fit i8")
    var flagged = (
        Op("add", L)
        .attr(Attr.word("nsw"))
        .attr(Attr.word("nuw"))
        .operand("a")
        .operand("a")
        .result("c", int_type(32))
    )
    _ = rejects(with_ops([flagged^]), "nuw before nsw")


def test_an_unknown_op_is_rejected() raises:
    var addi = Op("addi", L).operand("a").operand("a").result("c", int_type(32))
    var ds = rejects(with_ops([addi^]), "op addi is not registered")
    assert_true(ds[0].loc == Optional(L), shown(ds))


def test_an_operand_must_be_defined_in_the_function() raises:
    var undefined = (
        Op("add", L).operand("a").operand("nope").result("c", int_type(32))
    )
    _ = rejects(
        with_ops([undefined^]), "operand %nope is not defined in the function"
    )
    var g = Func("g").block(Block("entry").op(Op("ret", L).operand("a")))
    var m = module(with_ops(List[Op]())).func(g^)
    var ds = verify(m, core_registry())
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].func == Optional(String("g")), shown(ds))
    assert_true("operand %a is not defined" in ds[0].message, shown(ds))


def test_value_names_are_unique() raises:
    var again = Op("const", L).attr(Attr.int(1)).result("a", int_type(32))
    _ = rejects(with_ops([again^]), "value %a is defined more than once")
    var twice = (
        Func("f")
        .param("x", int_type(8))
        .param("x", int_type(8))
        .block(Block("e").op(Op("ret", L)))
    )
    _ = rejects(twice^, "value %x is defined more than once")


def test_names_and_labels_are_name_characters() raises:
    var spaced = Op("const", L).attr(Attr.int(1)).result("c d", int_type(32))
    _ = rejects(
        with_ops([spaced^]),
        'value name "c d" is not one or more name characters',
    )
    var empty = Op("const", L).attr(Attr.int(1)).result("", int_type(32))
    _ = rejects(with_ops([empty^]), 'value name ""')
    var f = Func("f").block(Block("a-b").op(Op("ret", L)))
    _ = rejects(f^, 'label "a-b" is not one or more name characters')
    var inner = Region(
        [Block("in ner").param("x y", int_type(8)).op(Op("ret", L))]
    )
    var g = Func("f")
    var r = g.body.add_region(inner^)
    g = g^.block(Block("entry").op(Op("ret", L).region(r)))
    var ds = rejects(g^, 'label "in ner"')
    var found = False
    for d in ds:
        if 'value name "x y"' in d.message:
            found = True
    assert_true(found, shown(ds))


def test_every_type_decodes_and_is_valid() raises:
    var f = (
        Func("f").param("x", Type.word("u8")).block(Block("e").op(Op("ret", L)))
    )
    _ = rejects(f^, "the type of %x, u8, does not decode")
    var g = (
        Func("f").result(Type.word("i032")).block(Block("e").op(Op("ret", L)))
    )
    _ = rejects(
        g^,
        (
            "a result type of the function, i032, does not decode: the width"
            " of i032 has a leading zero"
        ),
    )
    var h = Func("f").param("x", Type.word("u8")).result(Type.word("u8"))
    h = h^.block(Block("e").op(Op("ret", L).operand("x")))
    _ = rejects(h^, "ret returns values of core types, not u8")


def test_ops_with_successors_need_their_registration() raises:
    var br = Op("ret", L).operand("a").succ("b", List[String]())
    var f = with_ops(List[Op]()).block(Block("b").op(Op("ret", L).operand("a")))
    f.body.blocks[0].ops[0] = br^
    _ = rejects(f^, "ret has 1 successors, and its registration says 0")


def test_every_op_has_a_location() raises:
    """No op exists without a location: `Op` takes one, and the field is
    not optional. `unknown` is an entry of the table like any other."""
    var op = Op("ret", LocRef(3))
    assert_equal(op.loc, LocRef(3))
    var m = module(Func("f").block(Block("e").op(op^)))
    var ds = verify(m, core_registry())
    var found = False
    for d in ds:
        if "@3 is not in the location table" in d.message:
            found = True
    assert_true(found, shown(ds))
    _ = m.locs.insert(LocRef(3), Location.unknown())
    var after = verify(m, core_registry())
    assert_equal(len(after), 0, shown(after))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
