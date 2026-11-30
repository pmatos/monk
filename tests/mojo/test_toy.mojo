"""A test-only dialect, registered from outside `monk_ir`, shows that a new
dialect needs no change to the IR, the parser or the printer (G0). The port
of funk's `tests/toy.rs`.

Its name is `toy`, so its ops and types are named `toy.` and a word, and
the registry routes them to it by that prefix (ADR-2026-11-09-1543). It
depends on the core, whose types its ops take.
"""

from std.collections import Dict
from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import core_type, int_type, int_width
from monk_ir.effects import Effects
from monk_ir.ir.attr import INT, SYM, Attr, Type
from monk_ir.ir.module import Func, Module
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import (
    OpContext,
    OpShape,
    OpSpec,
    OpTypes,
    TypeCheck,
    TypeSpec,
)
from monk_ir.text.errors import ParseError
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from cases import any_contains, assert_lines, parse_error, parse_or_fail


def toy_check(name: String, cx: OpContext, op: OpTypes) raises:
    """`toy.make` is not allowed in `@forbidden`."""
    if name == "toy.make" and cx.func == "forbidden":
        raise Error("toy.make is not allowed in @forbidden")


def toy_effects(name: String, op: OpTypes) -> Effects:
    """`toy.br` and `toy.cond` are terminators, so they are control; the
    other toy ops are pure."""
    var e = Effects.pure()
    e.control = name == "toy.br" or name == "toy.cond"
    return e^


def toy_op(
    var name: String, decode: def(String, OpTypes) thin raises -> OpShape
) -> OpSpec:
    """An op of the toy dialect, with its decoding as a function."""
    return OpSpec(name^, decode, toy_effects).with_check(toy_check)


def toy_types(ty: Type) -> Optional[TypeCheck]:
    """`toy.tok`, and `toy.vec(N)` for a positive `N`."""
    if ty.name == "toy.tok" and not ty.args:
        return TypeCheck.valid()
    if ty.name != "toy.vec":
        return None
    if ty.args and len(ty.args.value()) == 1:
        ref n = ty.args.value()[0]
        if n.kind() == INT and n.text() == "0":
            return TypeCheck.invalid("a toy.vec holds at least one element")
        if n.kind() == INT and not n.text().startswith("-"):
            return TypeCheck.valid()
    return TypeCheck.malformed("toy.vec takes one size")


def is_type(ty: Type, name: String) -> Bool:
    """Whether `ty` is named `name`."""
    return ty.name == name


def plain(ok: Bool, var shape: OpShape) raises -> OpShape:
    """`shape` when `ok`, or why a toy op does not decode."""
    if ok:
        return shape^
    raise Error("toy op used at the wrong types")


def term(successors: Int) -> OpShape:
    """The shape of a terminator with `successors` successors."""
    var s = OpShape()
    s.terminator = True
    s.successors = successors
    return s^


def decode_make(name: String, o: OpTypes) raises -> OpShape:
    """`toy.make`: no operands, one `toy.tok`."""
    return plain(
        len(o.operands) == 0
        and len(o.results) == 1
        and is_type(o.results[0], "toy.tok"),
        OpShape(),
    )


def decode_use(name: String, o: OpTypes) raises -> OpShape:
    """`toy.use`: one `toy.tok`, one integer."""
    var ok = (
        len(o.operands) == 1
        and is_type(o.operands[0], "toy.tok")
        and len(o.results) == 1
        and Bool(int_width(o.results[0]))
    )
    return plain(ok, OpShape())


def decode_mix(name: String, o: OpTypes) raises -> OpShape:
    """`toy.mix`: one attribute, and core types only."""
    var ok = len(o.attrs) == 1
    for t in o.operands:
        ok = ok and Bool(core_type(t))
    for t in o.results:
        ok = ok and Bool(core_type(t))
    return plain(ok, OpShape())


def decode_br(name: String, o: OpTypes) raises -> OpShape:
    """`toy.br`: a terminator with one successor."""
    return plain(len(o.operands) == 0 and len(o.results) == 0, term(1))


def decode_cond(name: String, o: OpTypes) raises -> OpShape:
    """`toy.cond`: a terminator on an `i1` with two successors."""
    return plain(o.operands == [int_type(1)] and len(o.results) == 0, term(2))


def decode_ref(name: String, o: OpTypes) raises -> OpShape:
    """`toy.ref`: refers to one symbol."""
    if len(o.attrs) == 1 and o.attrs[0].kind() == SYM:
        var s = OpShape()
        s.symbols.append(o.attrs[0].text())
        return s^
    raise Error("toy.ref refers to one symbol")


def decode_scope(name: String, o: OpTypes) raises -> OpShape:
    """`toy.scope`: no operands and no results."""
    return plain(len(o.operands) == 0 and len(o.results) == 0, OpShape())


def toy() -> Dialect:
    """The toy dialect."""
    return (
        Dialect("toy")
        .depends_on(CORE_NAME)
        .with_types(TypeSpec(toy_types))
        .op(toy_op("toy.make", decode_make))
        .op(toy_op("toy.use", decode_use))
        .op(toy_op("toy.mix", decode_mix))
        .op(toy_op("toy.br", decode_br))
        .op(toy_op("toy.cond", decode_cond))
        .op(toy_op("toy.ref", decode_ref))
        .op(toy_op("toy.scope", decode_scope))
    )


def registry() -> Registry:
    """The core and the toy dialect."""
    var r = core_registry()
    try:
        r.register(toy())
    except e:
        abort(String("the toy dialect registers: ", e))
    return r^


def toy_module_text() -> String:
    """The toy module, with a line that no dialect decodes."""
    var lines: List[String] = [
        "dialects toy",
        "",
        "func @g(%n: i32, %c: i1) -> i32 {",
        "^entry:",
        "  %t: toy.tok = toy.make @1",
        "  %x: i32 = toy.use %t @2",
        '  %m: i32 = toy.mix pair(1, -2, "s", @"1", w(), x) %x, %n @2',
        "  toy.ref @g @0",
        '  toy.ref @"1" @0',
        "  toy.cond %c, ^left(%m), ^right @3",
        "^left(%l: i32):",
        "  toy.br ^join(%l) @3",
        "^right:",
        "  toy.br ^join(%n) @3",
        "^join(%j: i32):",
        "  %v: toy.vec(4) = toy.make2 @0",
        "  ret %j @4",
        "}",
        "",
        'func @"1"() {',
        "^entry:",
        "  ret @0",
        "}",
        "",
        "locs {",
        "  @0 = unknown",
        '  @1 = "toy.c":1:1 to 1:9',
        '  @2 = name("x")',
        "  @3 = derived(@1)",
        "  @4 = fused(@1, @2)",
        "}",
    ]
    return String("\n".join(lines), "\n")


def toy_module() -> String:
    """The toy module without the line that no dialect decodes."""
    return toy_module_text().replace("  %v: toy.vec(4) = toy.make2 @0\n", "")


def funcs(m: Module) -> List[Func]:
    """The module's own functions, in order."""
    var out = List[Func]()
    for item in m.items:
        match item:
            case .func(f):
                out.append(f.copy())
            case _:
                pass
    return out^


def test_a_module_of_toy_ops_parses_verifies_prints_and_round_trips() raises:
    var reg = registry()
    var text = toy_module()
    var m = parse_or_fail(text, reg)
    assert_lines(diags_of(m, reg), [])
    assert_equal(print_module(m), text)
    assert_true(parse_or_fail(print_module(m), reg) == m)
    var d = reg.dialect_of("toy.mix")
    assert_true(d and d.value() == "toy")
    d = reg.dialect_of("add")
    assert_true(d and d.value() == "core")


def test_toy_ops_declare_their_effects_through_the_registry() raises:
    """Each op of the toy module has the effects its dialect declares,
    through the registry: a terminator is control, as the Lean obligation
    `notControl` asks, and every other op of the module, toy or core, is
    pure."""
    var reg = registry()
    var m = parse_or_fail(toy_module(), reg)
    for f in funcs(m):
        var types = Dict[String, Type]()
        for b in f.body.blocks:
            for d in f.params:
                types[d.name] = d.ty.copy()
            for d in b.params:
                types[d.name] = d.ty.copy()
            for op in b.ops:
                for d in op.results:
                    types[d.name] = d.ty.copy()
        for b in f.body.blocks:
            for i in range(len(b.ops)):
                ref op = b.ops[i]
                var operands = List[Type]()
                for x in op.operands:
                    operands.append(types[x].copy())
                var results = List[Type]()
                for d in op.results:
                    results.append(d.ty.copy())
                var at = OpTypes(op.attrs.copy(), operands^, results^)
                var want = Effects.pure()
                want.control = i + 1 == len(b.ops)
                var got = reg.effects(op.name, at)
                assert_true(got and got.value() == want, op.name)


def test_an_op_or_type_that_no_dialect_decodes_is_a_parse_error() raises:
    var e = parse_error(toy_module_text(), registry())
    assert_true("unknown op toy.make2" in e.reason, String(e))
    e = parse_error(toy_module(), core_registry())
    assert_true("toy.tok is not a type" in e.reason, String(e))
    var wrong = toy_module().replace("toy.use %t", "toy.use %n")
    e = parse_error(wrong, registry())
    assert_true("toy op used at the wrong types" in e.reason, String(e))
    var bad_ty = toy_module().replace("%c: i1)", "%c: i1, %v: toy.vec())")
    e = parse_error(bad_ty, registry())
    assert_true("toy.vec takes one size" in e.reason, String(e))


def branches(body: String) -> String:
    """A function `@f(%n: i32, %c: i1) -> i32` with this body, in a module
    whose dialect set names `toy`."""
    return String(
        "dialects toy\n\nfunc @f(%n: i32, %c: i1) -> i32 {\n",
        body,
        "}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def diags_of(m: Module, reg: Registry) -> List[String]:
    """The diagnostics of `m`, as funk's `Display` writes them."""
    var out = List[String]()
    for d in verify(m, reg):
        out.append(String(d))
    return out^


def diags(text: String) raises -> List[String]:
    """The diagnostics of a text that parses with the toy registry."""
    var reg = registry()
    return diags_of(parse_or_fail(text, reg), reg)


def test_branches_with_block_arguments_are_valid() raises:
    var text = branches(
        "^entry:\n  toy.cond %c, ^left(%n), ^right @0\n^left(%l: i32):\n "
        " toy.br ^join(%l) @0\n^right:\n  toy.br ^join(%n) @0\n^join(%j:"
        " i32):\n  ret %j @0\n"
    )
    assert_lines(diags(text), [])
    var looped = (
        "^entry:\n  toy.br ^loop(%n) @0\n^loop(%i: i32):\n  %k: i32 = add %i,"
        " %n @0\n  toy.cond %c, ^loop(%k), ^exit @0\n^exit:\n  ret %n @0\n"
    )
    assert_lines(diags(branches(looped)), [])


def test_a_definition_must_dominate_its_uses_across_blocks() raises:
    var text = branches(
        "^entry:\n  toy.cond %c, ^left, ^right @0\n^left:\n  %x: i32 = add"
        " %n, %n @0\n  toy.br ^join @0\n^right:\n  toy.br ^join @0\n^join:\n "
        " ret %x @0\n"
    )
    var ds = diags(text)
    assert_true(
        any_contains(
            ds, "%x is defined in ^left, which does not dominate ^join"
        ),
        String(len(ds), " diagnostics"),
    )
    var arg = branches(
        "^entry:\n  toy.cond %c, ^left(%n), ^right @0\n^left(%l: i32):\n "
        " toy.br ^right @0\n^right:\n  ret %l @0\n"
    )
    ds = diags(arg)
    assert_true(
        any_contains(
            ds, "%l is an argument of ^left, which does not dominate ^right"
        ),
        String(len(ds), " diagnostics"),
    )


def test_a_block_that_branches_cannot_reach_is_rejected() raises:
    var text = branches(
        "^entry:\n  toy.br ^b @0\n^b:\n  ret %n @0\n^island:\n  toy.br ^b @0\n"
    )
    var ds = diags(text)
    assert_equal(len(ds), 1)
    assert_true("block ^island is not reachable from the entry" in ds[0], ds[0])


def test_successors_are_checked_against_the_registration() raises:
    var ds = diags(
        branches(
            "^entry:\n  toy.br ^a, ^b @0\n^a:\n  ret %n @0\n^b:\n  ret %n @0\n"
        )
    )
    assert_true(
        any_contains(
            ds, "toy.br has 2 successors, and its registration says 1"
        ),
        String(len(ds), " diagnostics"),
    )
    ds = diags(branches("^entry:\n  toy.br ^b(%n) @0\n^b:\n  ret %n @0\n"))
    assert_true(
        any_contains(ds, "passes (i32) but the block takes ()"),
        String(len(ds), " diagnostics"),
    )


def test_a_symbol_that_an_op_refers_to_must_name_a_function() raises:
    var ds = diags(branches("^entry:\n  toy.ref @missing @0\n  ret %n @0\n"))
    assert_true(
        any_contains(ds, "toy.ref refers to @missing, which names no function"),
        String(len(ds), " diagnostics"),
    )
    assert_lines(diags(branches("^entry:\n  toy.ref @f @0\n  ret %n @0\n")), [])


def test_a_dialect_rule_can_read_the_op_context() raises:
    var text = (
        "dialects toy\n\nfunc @forbidden() {\n^entry:\n  %t: toy.tok = toy.make"
        " @0\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    assert_true(
        any_contains(diags(text), "toy.make is not allowed in @forbidden")
    )


def test_regions_and_their_kinds_round_trip_and_validation_rejects_them() raises:
    var text = branches(
        "^entry:\n  toy.scope {\n    ^inner(%k: i32):\n      toy.scope {"
        " toy.graph\n      } {\n        ^deeper:\n          ret %k @0\n     "
        " } @0\n  } @0\n  ret %n @0\n"
    )
    var reg = registry()
    var m = parse_or_fail(text, reg)
    assert_equal(print_module(m), text)
    var fs = funcs(m)
    assert_true(len(fs) > 0, "a function")
    ref body = fs[0].body
    ref outer = body.blocks[0].ops[0]
    ref inner = body.inner[outer.regions[0]].blocks[0].ops[0]
    assert_false(Bool(body.inner[outer.regions[0]].kind))
    assert_equal(len(inner.regions), 2)
    var first = body.inner[inner.regions[0]].kind
    assert_true(first and first.value() == "toy.graph")
    assert_false(Bool(body.inner[inner.regions[1]].kind))
    var copy = m.copy()
    assert_true(copy == m)
    assert_equal(print_module(copy), text)
    assert_equal(hash(copy), hash(m))
    var plain = parse_or_fail(text.replace(" toy.graph", ""), reg)
    assert_true(plain != m)
    assert_true(
        any_contains(
            diags(text), "the regions of toy.scope are not of the kinds"
        )
    )


def error_at(body: String, reg: Registry) raises -> ParseError:
    """The parse error of a function whose region holds `body`."""
    var text = String(
        (
            "func @f(%a: i32) {\n^e:\n  %b: i32 = toy.mix 1 %a @0\n  toy.scope"
            " {\n  ^r(%c: i32):\n    %d: i32 = toy.mix 2 %a, %c @0\n"
        ),
        body,
        "  } @0\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    return parse_error(text, reg)


def test_errors_inside_regions_point_at_their_text() raises:
    """Decoding finds the position of each definition, op and operand by the
    order of the text, which must be the order in which it walks the blocks
    and ops of nested regions."""
    var reg = registry()
    var e = error_at("    %e: i32 = toy.mix 3 %d, %zz @0\n", reg)
    assert_equal(e.pos.line, 7, e.reason)
    assert_equal(e.pos.col, 29, e.reason)
    assert_true("%zz is not defined" in e.reason, e.reason)
    e = error_at(
        "    toy.scope {\n    ^s:\n      %b: i32 = toy.mix 4 %a @0\n    } @0\n",
        reg,
    )
    assert_equal(e.pos.line, 9, e.reason)
    assert_equal(e.pos.col, 7, e.reason)
    assert_true("%b is defined twice" in e.reason, e.reason)
    e = error_at(
        (
            "    toy.scope {\n    ^s:\n      toy.mix 5 %c @0\n      toy.nope %d"
            " @0\n    } @0\n"
        ),
        reg,
    )
    assert_equal(e.pos.line, 10, e.reason)
    assert_equal(e.pos.col, 7, e.reason)
    assert_true("unknown op toy.nope" in e.reason, e.reason)


def test_types_are_extensible_and_checked() raises:
    var text = (
        "dialects toy\n\nfunc @f(%v: toy.vec(0)) {\n^entry:\n  ret"
        " @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    assert_true(
        any_contains(diags(text), "a toy.vec holds at least one element")
    )
    var ok = text.replace("toy.vec(0)", "toy.vec(3)")
    assert_lines(diags(ok), [])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
