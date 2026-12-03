"""A function's signature (#51): the attributes after a parameter's or a
result's type, which the dialect of that type reads, and `...` at the end
of the parameters (ADR-2026-11-21-1307). The core allows one marker,
`sext` or `zext`, on an integer narrower than 32 bits, and no koan
function is variadic. The port of funk's
`crates/funk-ir/tests/signatures.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.dialects.core.types import int_type
from monk_ir.ir.globals import EXPORTED, INTERNAL
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from common import diagnostics, one_func, parse_err, parse_ok, rejects
from koan_checks import shown


def module_of(var f: Func) -> Module:
    """A module of `f` whose location table has `@0`."""
    var m = Module()
    _ = m.locs.push(Location.unknown())
    return m^.func(f^)


def marked() -> Func:
    """`@f(%c: i8 sext, %n: i32) -> i8 zext`, which returns `%c`."""
    return (
        Func("f")
        .marked_param("c", int_type(8), [Attr.word("sext")])
        .param("n", int_type(32))
        .marked_result(int_type(8), [Attr.word("zext")])
        .block(Block("e").op(Op("ret", LocRef(0)).operand("c")))
    )


def test_markers_print_after_their_types_and_read_back() raises:
    var m = module_of(marked())
    var text = print_module(m)
    assert_true(
        text.startswith("func @f(%c: i8 sext, %n: i32) -> i8 zext {\n"), text
    )
    assert_true(parse_ok(text) == m, text)
    assert_equal(len(verify(m, core_registry())), 0)


def test_function_linkage_round_trips_with_signature_markers() raises:
    var f = marked()
    assert_equal(f.linkage, INTERNAL)
    f.linkage = EXPORTED
    var m = module_of(f^)
    var text = print_module(m)
    assert_true(
        text.startswith("func export @f(%c: i8 sext, %n: i32) -> i8 zext {"),
        text,
    )
    assert_true(parse_ok(text) == m, text)
    assert_equal(len(verify(m, core_registry())), 0)


def test_function_built_from_its_fields_defaults_to_internal() raises:
    var f = marked()
    var rebuilt = Func(
        f.name,
        f.params.copy(),
        f.results.copy(),
        f.body.copy(),
        f.param_attrs.copy(),
        f.result_attrs.copy(),
        False,
    )
    assert_true(rebuilt == f)
    assert_equal(rebuilt.linkage, INTERNAL)


def test_unknown_function_linkage_is_rejected() raises:
    var f = marked()
    f.linkage = 99
    var ds = verify(module_of(f^), core_registry())
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(ds[0].message, "unknown function linkage")


def test_a_function_holds_no_empty_lists_of_attributes_at_the_end() raises:
    var text = one_func(
        "func @f(%a: i8 sext, %b: i8) -> i8, i8 {\n^e:\n  ret %a, %b @0\n}\n"
    )
    var m = parse_ok(text)
    match m.items[0]:
        case .func(f):
            var want = List[List[Attr]]()
            want.append([Attr.word("sext")])
            assert_true(f.param_attrs == want)
            assert_equal(len(f.result_attrs), 0)
            assert_equal(len(f.param_attrs_of(1)), 0)
        case _:
            raise Error(String("not a function:\n", text))


def test_the_core_allows_one_marker_on_a_narrow_integer() raises:
    var tys: List[String] = ["i1", "i8", "i16", "i31"]
    var markers: List[String] = ["sext", "zext"]
    for ty in tys:
        for m in markers:
            var text = one_func(
                String(
                    "func @f(%a: ",
                    ty,
                    " ",
                    m,
                    ") -> ",
                    ty,
                    " ",
                    m,
                    " {\n^e:\n  ret %a @0\n}\n",
                )
            )
            var ds = diagnostics(text)
            assert_equal(len(ds), 0, String(text, shown(ds)))
    var bad_tys: List[String] = ["i32", "i64", "f32", "ptr", "i8", "i8", "i8"]
    var bad_markers: List[String] = [
        "sext",
        "zext",
        "zext",
        "sext",
        "nsw",
        "sext zext",
        "sext(1)",
    ]
    for i in range(len(bad_tys)):
        var text = one_func(
            String(
                "func @f(%a: ",
                bad_tys[i],
                " ",
                bad_markers[i],
                ") {\n^e:\n  ret @0\n}\n",
            )
        )
        _ = rejects(
            text, "the attributes of parameter %a are not ones its type allows"
        )


def test_a_fir_function_is_not_variadic() raises:
    var params: List[String] = ["...", "%a: i32, ..."]
    for p in params:
        var text = one_func(String("func @f(", p, ") {\n^e:\n  ret @0\n}\n"))
        _ = rejects(text, "a koan function is not variadic")
    var m = module_of(marked().with_variadic())
    assert_true(
        print_module(m).startswith(
            "func @f(%c: i8 sext, %n: i32, ...) -> i8 zext {\n"
        )
    )


def test_attributes_held_in_another_form_are_rejected() raises:
    var f = marked()
    f.param_attrs.append(List[Attr]())
    var ds = verify(module_of(f^), core_registry())
    var found = False
    for d in ds:
        if "in another form than the text reads" in d.message:
            found = True
    assert_true(found, shown(ds))


def stops_at(text: String, line: Int, col: Int, message: String) raises:
    """Asserts that the module of `text` is a parse error at `line` and
    `col` for the reason `message`."""
    var e = parse_err(one_func(text))
    assert_equal(e.pos.line, line, text)
    assert_equal(e.pos.col, col, text)
    assert_equal(e.reason, message, text)


def test_only_a_funcs_signature_carries_attributes_or_ends_in_an_ellipsis() raises:
    stops_at(
        "func @f(%a: i8) sext {\n}\n",
        1,
        17,
        "a func with no results has no attributes",
    )
    stops_at(
        "module @m(%a: i8 sext) {\n}\n",
        1,
        18,
        "only a func's or an extern's parameters carry attributes",
    )
    stops_at(
        "module @m(...) {\n}\n",
        1,
        11,
        "only a func's or an extern's parameters end in ...",
    )
    stops_at(
        "toy.c @c() -> i8 sext, i8 {\n}\n",
        1,
        18,
        "only a func's or an extern's results carry attributes",
    )
    stops_at("func @f(..., %a: i8) {\n}\n", 1, 12, "expected ), found ,")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
