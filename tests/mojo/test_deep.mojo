"""Koan has no nesting limit (ADR-2026-10-30-1549). Texts and IR nested a
million levels deep, in attributes, regions and items, the attributes of
an item of a dialect's kind included, parse, print, verify, clone, compare
and drop, where a walk that recursed once per level would overflow the
stack within a few thousand levels. The port of funk's
`crates/funk-ir/tests/deep.rs`.

funk runs each test on a thread with a 256 KiB stack, and also hashes and
debug-formats each module. The standard library of Mojo starts no thread
of a given stack size, so the tests run on the main thread, whose stack
the shell's `ulimit -s` sets: a binary built from this file passes under
`ulimit -s 256`. monk's `Module` hashes a key whose size grows with the
module, not with its depth. It has no debug form, Rust's `{:?}`, so that
check has no port."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.dialect import NAME, core_registry
from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, AttrNode
from monk_ir.ir.module import DialectItem, Func, Item, Module, NestedModule
from monk_ir.registry.registry import Dialect, Registry
from monk_ir.registry.spec import (
    FuncContext,
    ItemKindSpec,
    OpShape,
    OpSpec,
    OpTypes,
)
from monk_ir.text.errors import ParseError
from monk_ir.text.parse import parse
from monk_ir.text.printer import print_module
from monk_ir.verify.module import verify

comptime DEPTH = 1_000_000


def toy_nest_decode(name: String, op: OpTypes) raises -> OpShape:
    """`toy.nest`: an op with any attributes and regions, and no values."""
    if len(op.operands) == 0 and len(op.results) == 0:
        return OpShape()
    raise Error("toy.nest defines and uses no values")


def toy_nest_effects(name: String, op: OpTypes) -> Effects:
    """`toy.nest` is pure."""
    return Effects.pure()


def toy_box_check(name: String, cx: FuncContext, item: DialectItem) raises:
    """`toy.box`: a kind of item with any attributes."""
    return


def registry() raises -> Registry:
    """The core and `toy`, with `toy.nest` and `toy.box`."""
    var reg = core_registry()
    var toy = (
        Dialect("toy")
        .depends_on(NAME)
        .op(OpSpec("toy.nest", toy_nest_decode, toy_nest_effects))
        .item_kind(ItemKindSpec("toy.box", toy_box_check))
    )
    try:
        reg.register(toy^)
    except e:
        raise Error(String("the toy dialect registers: ", e))
    return reg^


def repeat(s: StringSpan, n: Int) -> String:
    """`s`, `n` times."""
    var out = String(capacity_bytes=s.byte_length() * n)
    for _ in range(n):
        out += s
    return out^


def module_text(body: String) -> String:
    """`@f` with `body` in its entry block, before `ret`, in a module
    whose dialect set names `toy` and whose table has `@0`."""
    return String(
        "dialects toy\n\nfunc @f() {\n^e:\n",
        body,
        "  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )


def attr_text(depth: Int) -> String:
    """A text of `depth` attributes, each applying `h` to the next."""
    var attr = String(repeat("h(", depth), "x", repeat(")", depth))
    return module_text(String("  toy.nest ", attr, " @0\n"))


def item_attr_text(depth: Int) -> String:
    """A `toy.box` whose attribute applies `h` `depth` times."""
    var attr = String(repeat("h(", depth), "x", repeat(")", depth))
    return String("dialects toy\n\ntoy.box @b() ", attr, " {\n}\n\nlocs {\n}\n")


def region_text(depth: Int) -> String:
    """A text of `depth` regions, each holding a block whose op holds the
    next, written without indentation."""
    return module_text(
        String(repeat("toy.nest {\n^e:\n", depth), repeat("} @0\n", depth))
    )


def module_nest_text(depth: Int) -> String:
    """A text of `depth` nested modules, each holding the next, written
    without indentation."""
    return String(
        repeat("module @m() {\n", depth),
        repeat("}\n", depth),
        "\nlocs {\n}\n",
    )


def parse_ok(text: String, reg: Registry) raises -> Module:
    """Parses `text` with `reg`, or fails the test."""
    try:
        return parse(text, reg)
    except e:
        raise Error(String("the text does not parse: ", e))


def parse_err(text: String, reg: Registry) raises -> ParseError:
    """The parse error of a text that `reg` must reject."""
    try:
        _ = parse(text, reg)
    except e:
        return e^
    raise Error("parsed a text it must reject")


def copies_and_compares(m: Module, var copy: Module) raises:
    """Checks that `copy`, a clone of `m` changed at its deepest point,
    differs from `m`, and that an unchanged clone equals it, so the
    comparison reaches the deepest point."""
    var same = m.copy()
    assert_true(same == m)
    assert_equal(hash(same), hash(m))
    assert_true(not (copy == m))


def entry_func(m: Module) raises -> Func:
    """A copy of `@f`, the module's first item."""
    match m.items[0]:
        case .func(f):
            return f.copy()
        case _:
            raise Error("a function")


def innermost_module(m: Module) raises -> Int:
    """The index in `m.nested` of the innermost nested module of `m`,
    whose modules each hold one."""
    var n: Int
    match m.items[0]:
        case .module(i):
            n = i
        case _:
            raise Error("a nested module")
    while True:
        if len(m.nested[n].items) == 0:
            return n
        match m.nested[n].items[0]:
            case .module(i):
                n = i
            case _:
                return n


def test_attributes_nest_to_any_depth() raises:
    var text = attr_text(DEPTH)
    var reg = registry()
    var m = parse_ok(text, reg)
    assert_true(print_module(m) == text)
    assert_equal(len(verify(m, reg)), 0)
    var copy = m.copy()
    var f = entry_func(copy)
    ref nodes = f.body.blocks[0].ops[0].attrs[0].nodes
    nodes[len(nodes) - 1] = AttrNode(WORD, "y", 0, 1)
    copy.items[0] = Item.func(f^)
    copies_and_compares(m, copy^)


def test_item_attributes_nest_to_any_depth() raises:
    var text = item_attr_text(DEPTH)
    var reg = registry()
    var m = parse_ok(text, reg)
    assert_true(print_module(m) == text)
    assert_equal(len(verify(m, reg)), 0)
    var copy = m.copy()
    var item: DialectItem
    match copy.items[0]:
        case .dialect(i):
            item = i.copy()
        case _:
            raise Error("a toy.box")
    ref nodes = item.attrs[0].nodes
    nodes[len(nodes) - 1] = AttrNode(WORD, "y", 0, 1)
    copy.items[0] = Item.dialect(item^)
    copies_and_compares(m, copy^)


def test_regions_nest_to_any_depth() raises:
    var text = region_text(DEPTH)
    var reg = registry()
    var m = parse_ok(text, reg)
    var ds = verify(m, reg)
    assert_equal(len(ds), DEPTH)
    for d in ds:
        assert_equal(
            d.message,
            (
                "the regions of toy.nest are not of the kinds that its"
                " registration states"
            ),
        )
    var copy = m.copy()
    var f = entry_func(copy)
    var r = f.body.blocks[0].ops[0].regions[0]
    while len(f.body.inner[r].blocks[0].ops) > 0:
        r = f.body.inner[r].blocks[0].ops[0].regions[0]
    f.body.inner[r].blocks[0].label = "f"
    copy.items[0] = Item.func(f^)
    copies_and_compares(m, copy^)


def test_regions_print_at_any_depth() raises:
    """The canonical text of regions grows with the square of their depth,
    as each level is indented two spaces deeper than the last, so they are
    printed 3,000 levels deep: tens of megabytes of text, and deep enough to
    overflow a printer that recursed once per level."""
    var depth = 3_000
    var body = String()
    for k in range(depth):
        var n = 2 + 4 * k
        body += String(
            repeat(" ", n), "toy.nest {\n", repeat(" ", n + 2), "^e:\n"
        )
    for k in range(depth - 1, -1, -1):
        body += String(repeat(" ", 2 + 4 * k), "} @0\n")
    var text = module_text(body)
    var m = parse_ok(text, registry())
    assert_true(print_module(m) == text)


def test_items_nest_to_any_depth() raises:
    var items = String(repeat("func @f() {\n", DEPTH), repeat("}\n", DEPTH))
    var e = parse_err(String(items, "\nlocs {\n}\n"), registry())
    assert_equal(e.pos.line, 2, String(e))
    assert_equal(e.pos.col, 1, String(e))
    assert_true("holds blocks, not items" in e.reason, String(e))


def test_modules_nest_to_any_depth() raises:
    """Nested modules (ADR-2026-11-10-1510) parse, verify, clone, compare
    and drop at any depth: each is a valid symbol table of its own, and a
    symbol named twice at the bottom is found. Their canonical text,
    indented two spaces deeper at each level, is printed 3,000 levels
    deep."""
    var text = module_nest_text(DEPTH)
    var reg = registry()
    var m = parse_ok(text, reg)
    assert_equal(len(verify(m, reg)), 0)
    var copy = m.copy()
    copy.nested[innermost_module(copy)].name = "n"
    copies_and_compares(m, copy^)
    var depth = 3_000
    var canonical = String()
    for k in range(depth):
        canonical += String(repeat(" ", 2 * k), "module @m() {\n")
    for k in range(depth - 1, -1, -1):
        canonical += String(repeat(" ", 2 * k), "}\n\n")
    canonical += "locs {\n}\n"
    var shallow = parse_ok(module_nest_text(depth), reg)
    assert_true(print_module(shallow) == canonical)
    var inner = innermost_module(m)
    var a = m.add_nested(NestedModule("d"))
    m.nested[inner].items.append(Item.module(a))
    var b = m.add_nested(NestedModule("d"))
    m.nested[inner].items.append(Item.module(b))
    var ds = verify(m, reg)
    assert_equal(len(ds), 1)
    assert_equal(ds[0].message, "the symbol @d names more than one item")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
