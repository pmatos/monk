"""Kinds of item that a dialect registers (ADR-2026-11-09-1543), on the
shared cases of `tests/dialects/item-kinds.cases`, which
`lean/KoanTest/ItemKinds.lean` reads too, so the two validators agree on
each of them. The port of funk's `tests/item_kinds.rs`.

The cases run with the core and a test dialect named `toy`, with the
type `toy.flag` and the kinds of item `toy.cell` and `toy.alias`, whose
rules are those of the Lean test dialect.
"""

from std.os import abort
from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME as CORE_NAME
from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.attr import SYM, Attr, Type
from monk_ir.ir.body import Def
from monk_ir.ir.module import DialectItem, Item, Module
from monk_ir.registry.errors import RegistryError
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import FuncContext, ItemKindSpec, TypeCheck, TypeSpec
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify
from cases import (
    Case,
    assert_lines,
    find_case,
    messages_of,
    parse_error,
    parse_or_fail,
    read_cases,
    register_error,
    shown,
)

comptime CASES = "tests/dialects/item-kinds.cases"
"""The shared cases."""


def flag_check(ty: Type) -> Optional[TypeCheck]:
    """`toy.flag`."""
    if ty.name == "toy.flag" and not ty.args:
        return TypeCheck.valid()
    return None


def cell_check(name: String, cx: FuncContext, item: DialectItem) raises:
    """A `toy.cell` holds a flag: no parameters, the one result
    `toy.flag`, and the one attribute 0 or 1."""
    var flag = len(item.results) == 1 and item.results[0] == Type.word(
        "toy.flag"
    )
    var bit = len(item.attrs) == 1 and (
        item.attrs[0] == Attr.int(0) or item.attrs[0] == Attr.int(1)
    )
    if len(item.params) == 0 and flag and bit:
        return
    raise Error("a cell holds a toy.flag, 0 or 1")


def alias_check(name: String, cx: FuncContext, item: DialectItem) raises:
    """A `toy.alias` has no parameters or results, and names a function of
    its table."""
    var names = False
    if len(item.attrs) == 1 and item.attrs[0].kind() == SYM:
        names = Bool(cx.symbols.func_type(item.attrs[0].text()))
    if len(item.params) == 0 and len(item.results) == 0 and names:
        return
    raise Error("an alias names a function of its table")


def no_rule(name: String, cx: FuncContext, item: DialectItem) raises:
    """A kind with no rule."""
    return


def kind(var word: String) -> ItemKindSpec:
    """A kind with the given word and no rule."""
    return ItemKindSpec(word^, no_rule)


def toy() -> Dialect:
    """The test dialect `toy`."""
    return (
        Dialect("toy")
        .depends_on(CORE_NAME)
        .with_types(TypeSpec(flag_check))
        .item_kind(ItemKindSpec("toy.cell", cell_check))
        .item_kind(ItemKindSpec("toy.alias", alias_check))
    )


def registry() -> Registry:
    """The core and the test dialect."""
    var r = core_registry()
    try:
        r.register(toy())
    except e:
        abort(String("the toy dialect registers: ", e))
    return r^


def cases() raises -> List[Case]:
    """The shared cases."""
    return read_cases(CASES)


def messages(name: String) raises -> List[String]:
    """The messages of the diagnostics of the case named `name`."""
    var reg = registry()
    var c = find_case(cases(), name)
    return messages_of(verify(parse_or_fail(c.text, reg, name), reg))


def ptr_cell(layout: String) -> String:
    """A `toy.cell` whose parameter is a pointer of memory 1, after the
    layout line `layout`, which may be empty;
    `lean/KoanTest/ItemKinds.lean` checks the same text."""
    return String(
        "dialects toy\n\n",
        layout,
        "toy.cell @c(%x: ptr(1)) -> toy.flag 1 {\n}\n\nlocs {\n}\n",
    )


def test_the_layout_declares_the_memories_of_an_items_types() raises:
    var reg = registry()
    var rule = (
        'the item breaks the rule of its kind "toy.cell": a cell holds a'
        " toy.flag, 0 or 1"
    )
    var undeclared = (
        "a type names memory 1, which the data layout does not declare"
    )
    var ds = verify(parse_or_fail(ptr_cell(""), reg), reg)
    assert_lines(messages_of(ds), [rule, undeclared])
    for d in ds:
        assert_true(d.func and d.func.value() == "c", shown(ds))
    ds = verify(
        parse_or_fail(
            ptr_cell("layout memory(1, unit(8), pointer(32), little)\n\n"), reg
        ),
        reg,
    )
    assert_lines(messages_of(ds), [rule])
    assert_true(ds[0].func and ds[0].func.value() == "c", shown(ds))


def test_the_shared_cases_are_all_read() raises:
    var cs = cases()
    assert_equal(len(cs), 16)
    var accepted = 0
    for c in cs:
        if c.accept():
            accepted += 1
    assert_equal(accepted, 4)


def test_each_case_parses_prints_as_itself_and_gets_its_verdict() raises:
    var reg = registry()
    for c in cases():
        var m = parse_or_fail(c.text, reg, c.name)
        assert_equal(print_module(m), c.text, c.name)
        var ds = verify(m, reg)
        assert_equal(len(ds) == 0, c.accept(), String(c.name, ": ", shown(ds)))


def test_a_kind_that_no_dialect_registers_has_no_rule_to_break() raises:
    assert_lines(
        messages("unregistered-kind"),
        ['no dialect registers the kind of item "toy.box"'],
    )


def test_the_rule_of_a_kind_is_its_dialects() raises:
    var ms = messages("cell-of-a-core-type")
    assert_equal(len(ms), 1)
    assert_true(
        ms[0].startswith('the item breaks the rule of its kind "toy.cell"'),
        ms[0],
    )


def test_the_kind_names_its_dialect_which_the_set_must_name() raises:
    assert_lines(
        messages("nested-cell-does-not-inherit-the-set"),
        [
            "the item writes a word of the dialect toy, which the module's"
            " dialect set does not name"
        ],
    )


def test_an_items_symbol_is_a_symbol_of_its_table() raises:
    assert_lines(
        messages("symbol-of-a-function"),
        ["the symbol @c names more than one item"],
    )


def test_an_item_of_a_dialects_kind_has_an_empty_body() raises:
    var e = parse_error(
        "toy.cell @c() {\n^entry:\n  ret @0\n}\n\nlocs {\n}\n", registry()
    )
    assert_equal(e.pos.line, 1)
    assert_equal(e.pos.col, 1)
    assert_equal(e.reason, "an item of a dialect's kind has an empty body")


def test_any_reader_decodes_an_item_of_a_dialects_kind() raises:
    var text = "toy.cell @c() -> toy.flag 1 {\n}\n\nlocs {\n}\n"
    var e = parse_error(text, core_registry())
    assert_true("toy.flag" in e.reason, String(e))
    var m = parse_or_fail(
        "toy.box @b() h(x) {\n}\n\nlocs {\n}\n", core_registry()
    )
    assert_true(len(m.items) > 0, print_module(m))
    match m.items[0]:
        case .dialect(i):
            assert_equal(i.kind, "toy.box")
            assert_equal(len(i.attrs), 1)
        case _:
            assert_true(False, print_module(m))


def test_a_built_item_prints_as_its_kind_writes_it() raises:
    var cell = DialectItem("toy.cell", "c")
    cell.results.append(Type.word("toy.flag"))
    cell.attrs.append(Attr.int(1))
    var m = Module().dialect("toy")
    m.items.append(Item.dialect(cell^))
    var text = "dialects toy\n\ntoy.cell @c() -> toy.flag 1 {\n}\n\nlocs {\n}\n"
    assert_equal(print_module(m), text)
    var ds = verify(m, registry())
    assert_equal(len(ds), 0, shown(ds))


def test_a_built_item_obeys_the_general_rules() raises:
    var bad = DialectItem("cell", "c")
    bad.attrs.append(Attr.word("not a word"))
    var m = Module()
    m.items.append(Item.dialect(bad^))
    assert_lines(
        messages_of(verify(m, registry())),
        [
            'the kind "cell" is not a word of a dialect',
            "an attribute of the item cannot be written",
            'no dialect registers the kind of item "cell"',
        ],
    )


def test_a_value_that_is_not_a_name_is_quoted_as_the_text_writes_it() raises:
    var cell = DialectItem("toy.cell", "c")
    for _ in range(2):
        cell.params.append(Def("a b", Type.word("i8")))
    var m = Module().dialect("toy")
    m.items.append(Item.dialect(cell^))
    var ms = messages_of(verify(m, registry()))
    assert_true(len(ms) >= 3, String(len(ms)))
    assert_lines(
        [ms[0], ms[1], ms[2]],
        [
            'the parameter %"a b" is not a name',
            'the parameter %"a b" is not a name',
            'the item defines %"a b" more than once',
        ],
    )


def test_registration_puts_each_kind_under_its_dialects_name() raises:
    var r = core_registry()
    var outside = register_error(r, Dialect("toy").item_kind(kind("gpu.cell")))
    assert_true(
        outside
        == RegistryError(
            RegistryError.ITEM_KIND_OUTSIDE_DIALECT, "toy", "gpu.cell"
        ),
        String(outside),
    )
    var bare = register_error(r, Dialect("toy").item_kind(kind("cell")))
    assert_equal(
        bare.kind, RegistryError.ITEM_KIND_OUTSIDE_DIALECT, String(bare)
    )
    var twice = register_error(
        r, Dialect("toy").item_kind(kind("toy.a")).item_kind(kind("toy.a"))
    )
    assert_equal(twice.kind, RegistryError.DUPLICATE_ITEM_KIND, String(twice))
    assert_equal(twice.word, "toy.a")
    assert_equal(String(twice), "kind of item toy.a is already registered")
    var core_kind = Registry()
    var core = register_error(
        core_kind, Dialect(CORE_NAME).item_kind(kind("global"))
    )
    assert_equal(
        core.kind, RegistryError.ITEM_KIND_OUTSIDE_DIALECT, String(core)
    )
    r.register(toy())
    assert_true(Bool(r.item_kind("toy.cell")) and not r.item_kind("toy.box"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
