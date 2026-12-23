"""A dialect's rule for the attributes of a signature sees their place, a
parameter or one of `n` results, and the layouts of the function's table
(`validSigAttrs` in `lean/Koan/Validation/Scope.lean`), as the core's
markers `byval` and `sret` of #53 need (`lean/Koan/Core/SigAttrs.lean`).

The test dialect `mark` has one type, `mark.v`, which allows `inp` after a
parameter's type, `out` after the type of a function's one result, and
`of(@L)` anywhere when `@L` names a layout of the table.
"""

from std.os import abort
from std.testing import TestSuite, assert_true

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.module import SymbolTable
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import SigPlace, TypeCheck, TypeSpec
from monk_ir.verify.module import verify
from cases import assert_lines, parse_or_fail


def mark_types(ty: Type) -> Optional[TypeCheck]:
    """`mark.v`, with no arguments."""
    if ty.name == "mark.v" and not ty.args:
        return TypeCheck.valid()
    return None


def mark_sig_attrs(
    ty: Type, attrs: List[Attr], place: SigPlace, symbols: SymbolTable
) -> Bool:
    """`inp` on a parameter, `out` on the one result, `of(@L)` for a
    layout `@L` of the table."""
    if len(attrs) == 0:
        return True
    if len(attrs) != 1:
        return False
    ref a = attrs[0]
    if a.is_word("inp"):
        return not place.is_result()
    if a.is_word("out"):
        return place.results and place.results.value() == 1
    var of = a.app_args("of")
    if of and len(of.value()) == 1 and of.value()[0].kind() == SYM:
        return Bool(symbols.layout(of.value()[0].text()))
    return False


def registry() -> Registry:
    """The core and the `mark` dialect."""
    var r = core_registry()
    try:
        r.register(
            Dialect("mark")
            .depends_on(CORE_NAME)
            .with_types(TypeSpec(mark_types).with_sig_attrs(mark_sig_attrs))
        )
    except e:
        abort(String("the mark dialect registers: ", e))
    return r^


def module(sig: String) -> String:
    """A module with the layout `@pair`, a function `@f` whose signature
    is `sig`, and an external declaration `@e` of the same signature. The
    core's `ret` returns only core values, so `@f` ends in
    `unreachable`."""
    var lines: List[String] = [
        "dialects mark",
        "",
        (
            "aggregate @pair() memory(0) size(16) align(8) field(0, i64)"
            " field(8, ptr) {"
        ),
        "}",
        "",
        String("extern @e", sig, " {"),
        "}",
        "",
        String("func @f", sig, " {"),
        "^entry:",
        "  unreachable @0",
        "}",
        "",
        "locs {",
        "  @0 = unknown",
        "}",
    ]
    return String("\n".join(lines), "\n")


def diags(sig: String) raises -> List[String]:
    """The diagnostics of the module with the signature `sig`."""
    var reg = registry()
    var m = parse_or_fail(module(sig), reg)
    var out = List[String]()
    for d in verify(m, reg):
        out.append(String(d))
    return out^


def says(got: List[String], who: String, what: String) -> Bool:
    """Whether one diagnostic of `got` names `who` and says `what`."""
    for line in got:
        if who in line and what in line:
            return True
    return False


def test_each_place_takes_its_own_attributes() raises:
    assert_lines(
        diags("(%a: mark.v inp, %b: mark.v of(@pair)) -> mark.v out"),
        [],
    )
    assert_lines(diags("(%a: mark.v) -> mark.v of(@pair)"), [])


def test_an_attribute_out_of_its_place_is_rejected() raises:
    var got = diags("(%a: mark.v out) -> mark.v inp")
    for who in ["@e", "@f"]:
        assert_true(
            says(got, who, "the attributes of parameter %a are not ones"),
            String(got),
        )
    assert_true(says(got, "@f", "a result of the function"), String(got))
    assert_true(says(got, "@e", "a result of the declaration"), String(got))


def test_the_rule_sees_how_many_results_there_are() raises:
    var got = diags("(%a: mark.v) -> mark.v out, mark.v")
    assert_true(says(got, "@f", "a result of the function"), String(got))
    assert_true(says(got, "@e", "a result of the declaration"), String(got))


def test_the_rule_sees_the_layouts_of_the_table() raises:
    for sig in ["(%a: mark.v of(@missing))", "(%a: mark.v of(@f))"]:
        var got = diags(sig)
        for who in ["@e", "@f"]:
            assert_true(
                says(got, who, "the attributes of parameter %a are not ones"),
                String(got),
            )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
