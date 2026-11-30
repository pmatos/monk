"""Tests of monk_ir's values: the tests of funk's `ir/names.rs`,
`text/chars.rs`, `ir/layout.rs`, `ir/aggregate.rs`, `ir/global.rs` and
`ir/nested.rs`, and of what monk keeps in lists where funk nests: an
attribute's nodes, a body's regions and a module's nested modules."""

from std.testing import assert_equal, assert_false, assert_true, TestSuite

from monk_ir.ir.aggregate import (
    Aggregate,
    AggregateDecoded,
    AggregateFault,
    Field,
    decode_aggregate,
)
from monk_ir.ir.attr import APP, AttrNode, Attr, Type
from monk_ir.ir.body import BLOCK, OP, REGION, ROOT, Block, Body, Op, Region
from monk_ir.ir.globals import (
    EXPORTED,
    AddrPiece,
    Global,
    GlobalDecoded,
    GlobalFault,
    InitPiece,
    decode_global,
)
from monk_ir.ir.int import Integer
from monk_ir.ir.layout import BIG, LIMIT, MemLayout, memory
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import OWN, Func, Item, Module, NestedModule
from monk_ir.ir.names import is_dialect_word, is_name, is_word, word_dialect
from monk_ir.text.chars import allowed_outside_strings, print_symbol, quote


def test_names_and_words_follow_the_spec() raises:
    assert_true(is_word("icmp") and is_word("gpu.launch") and is_word("_x"))
    assert_true(not is_word("1f") and not is_word("") and not is_word("a-b"))
    assert_true(is_name("0") and is_name("acc.1"))
    assert_true(not is_name("") and not is_name("a b"))
    assert_true(is_dialect_word("toy.cell") and not is_dialect_word("func"))
    assert_true(not is_dialect_word(".x") and not is_dialect_word("dialects"))


def test_a_word_names_the_dialect_before_its_first_dot() raises:
    assert_equal(word_dialect("gpu.launch").value(), "gpu")
    assert_equal(word_dialect("toy.a.b").value(), "toy")
    assert_false(Bool(word_dialect("add")))


def test_strings_have_one_spelling() raises:
    assert_equal(quote('a"b\\c\n\x01é'), '"a\\"b\\\\c\\n\\u{1}é"')
    assert_equal(
        quote("\u202e\u2066\ufeff\x85\u2028"),
        '"\\u{202e}\\u{2066}\\u{feff}\\u{85}\\u{2028}"',
    )
    for c in [34, 92, 9, 10, 0xE9]:
        assert_true(allowed_outside_strings(UInt32(c)))
    for c in [0xD, 0x85, 0x200E, 0x202E, 0x2066, 0xFEFF, 0x2028]:
        assert_false(allowed_outside_strings(UInt32(c)))
    assert_equal(print_symbol("sum"), "@sum")
    assert_equal(print_symbol("1"), '@"1"')
    assert_equal(print_symbol("a\nb"), '@"a\\nb"')
    assert_equal(print_symbol(""), '@""')


def entry(align: Optional[UInt32], non_integral: Bool) -> MemLayout:
    return MemLayout(1, 16, 32, BIG, align, non_integral)


def test_each_entry_reads_back() raises:
    for e in [
        MemLayout.default(),
        entry(None, False),
        entry(UInt32(4), False),
        entry(None, True),
        entry(UInt32(4), True),
    ]:
        assert_true(MemLayout.decode(e.to_type()).value() == e)
    assert_equal(
        String(entry(UInt32(4), True).to_type()),
        "memory(1, unit(16), pointer(32), big, align(4), nonintegral)",
    )


def base() -> List[Attr]:
    return [
        Attr.int(1),
        Attr.app("unit", [Attr.int(8)]),
        Attr.app("pointer", [Attr.int(64)]),
        Attr.word("little"),
    ]


def decodes(var args: List[Attr]) -> Bool:
    return Bool(MemLayout.decode(Type.app("memory", args^)))


def test_other_attributes_are_no_entry() raises:
    assert_true(decodes(base()))
    var a = base()
    a.append(Attr.word("nonintegral"))
    a.append(Attr.app("align", [Attr.int(8)]))
    assert_false(decodes(a^), "align after nonintegral")
    a = base()
    a[3] = Attr.word("middle")
    assert_false(decodes(a^))
    a = base()
    a[0] = Attr.int(-1)
    assert_false(decodes(a^))
    a = base()
    a[0] = Attr.int(Int128(LIMIT) + 1)
    assert_false(decodes(a^))
    a = base()
    a.swap_elements(1, 2)
    assert_false(decodes(a^))
    a = base()
    _ = a.pop()
    assert_false(decodes(a^))
    assert_false(Bool(MemLayout.decode(Type.word("memory"))))


def test_the_default_memory_is_in_every_layout() raises:
    assert_true(memory([], 0).value() == MemLayout.default())
    assert_false(Bool(memory([], 1)))
    assert_true(memory([entry(None, False)], 1).value() == entry(None, False))
    assert_equal(MemLayout.default().pointer_units(), 8)
    assert_equal(MemLayout.default().alignment(), 8)
    assert_equal(entry(None, False).alignment(), 2)
    var wide = MemLayout.default()
    wide.unit = 1
    wide.pointer = UInt32.max
    assert_equal(wide.alignment(), UInt64(1) << 32)
    var no_unit = MemLayout.default()
    no_unit.unit = 0
    assert_equal(no_unit.pointer_units(), 0)
    assert_equal(no_unit.alignment(), 1)


def test_a_repeated_field_rounds_its_elements_up_to_their_alignment() raises:
    assert_equal(Field.stride(3, 4), 4)
    assert_equal(Field.stride(10, 16), 16)
    assert_equal(Field.stride(5, 0), 0)
    var f = Field(0, Type.word("i24"), UInt64(4))
    assert_equal(f.extent(3, 4), 16)


def n(h: String, v: Int128) -> Attr:
    return Attr.app(h, [Attr.int(v)])


def any_type(t: Type) -> Bool:
    return True


def not_i0x(t: Type) -> Bool:
    return t != Type.word("i0x")


def fault(d: AggregateDecoded) -> Optional[AggregateFault]:
    match d:
        case .ok(_):
            return None
        case .err(f):
            return f.copy()


def test_aggregate_attributes_decode_as_the_spec_says() raises:
    var field = Attr.app("field", [Attr.int(8), Attr.word("ptr")])
    var a = decode_aggregate(
        "s", [n("memory", 0), n("size", 16), n("align", 8), field^], any_type
    )
    var want = Aggregate("s", 0, 16, 8).field(8, Type.word("ptr"), None)
    assert_true(a == AggregateDecoded.ok(want^))
    assert_true(
        fault(
            decode_aggregate(
                "s", [n("size", 0), n("memory", 0), n("align", 1)], any_type
            )
        ).value()
        == AggregateFault.memory()
    )
    assert_true(
        fault(
            decode_aggregate(
                "s", [n("memory", 0), n("size", -1), n("align", 1)], any_type
            )
        ).value()
        == AggregateFault.size()
    )
    var bad = Attr.app("field", [Attr.int(0), Attr.int(5)])
    assert_true(
        fault(
            decode_aggregate(
                "s",
                [n("memory", 0), n("size", 0), n("align", 1), bad^],
                any_type,
            )
        ).value()
        == AggregateFault.field(0)
    )
    assert_true(
        fault(decode_aggregate("s", [n("memory", 0)], any_type)).value()
        == AggregateFault.header()
    )
    # A field whose type does not decode is reported before a later field
    # that is not a field at all.
    var wide = Attr.app("field", [Attr.int(0), Attr.word("i0x")])
    var neg = Attr.app("field", [Attr.int(-1), Attr.word("i8")])
    assert_true(
        fault(
            decode_aggregate(
                "s",
                [n("memory", 0), n("size", 4), n("align", 4), wide^, neg^],
                not_i0x,
            )
        ).value()
        == AggregateFault.field(0)
    )


def gfault(d: GlobalDecoded) -> Optional[GlobalFault]:
    match d:
        case .ok(_):
            return None
        case .err(f):
            return f.copy()


def test_global_attributes_decode_as_the_spec_says() raises:
    var units = Attr.app("units", [Attr.int(1), Attr.int(2)])
    var addr = Attr.app("addr", [Attr.sym("g"), Attr.int(8)])
    var g = decode_global(
        "s",
        [
            n("size", 16),
            n("align", 8),
            Attr.word("const"),
            Attr.word("export"),
            units^,
            n("zeros", 6),
            addr^,
        ],
    )
    var want = Global("s", 0, 16, 8)
    want.constant = True
    want.linkage = EXPORTED
    want.init = [
        InitPiece.units([Integer.from_i128(1), Integer.from_i128(2)]),
        InitPiece.zeros(6),
        InitPiece.addr(AddrPiece("g", 8)),
    ]
    assert_true(g == GlobalDecoded.ok(want^))
    var m = decode_global("s", [n("memory", 2), n("size", 1), n("align", 1)])
    assert_true(m == GlobalDecoded.ok(Global("s", 2, 1, 1)))
    assert_true(
        gfault(
            decode_global("s", [n("memory", 0), n("size", 1), n("align", 1)])
        ).value()
        == GlobalFault.memory()
    )
    assert_true(
        gfault(decode_global("s", [n("align", 1), n("size", 1)])).value()
        == GlobalFault.size(0)
    )
    assert_true(
        gfault(decode_global("s", [n("size", 1), n("align", -1)])).value()
        == GlobalFault.align(1)
    )
    assert_true(
        gfault(decode_global("s", [n("size", 1)])).value()
        == GlobalFault.header()
    )
    # `export` before `const` leaves `const` as a piece, which it is not.
    assert_true(
        gfault(
            decode_global(
                "s",
                [
                    n("size", 1),
                    n("align", 1),
                    Attr.word("export"),
                    Attr.word("const"),
                ],
            )
        ).value()
        == GlobalFault.piece(3)
    )
    var zero = Attr.app("addr", [Attr.sym("g"), Attr.int(0)])
    assert_true(
        gfault(decode_global("s", [n("size", 1), n("align", 1), zero^])).value()
        == GlobalFault.piece(2)
    )
    var negative = Attr.app("units", [Attr.int(-1)])
    assert_true(
        gfault(
            decode_global("s", [n("size", 1), n("align", 1), negative^])
        ).value()
        == GlobalFault.piece(2)
    )


def test_attributes_print_and_compare_by_their_trees() raises:
    var a = Attr.app(
        "vec",
        [
            Attr.int(4),
            Attr.app("h", []),
            Attr.app("f", [Attr.string("s"), Attr.sym("1")]),
            Attr.float("1.5"),
        ],
    )
    assert_equal(String(a), 'vec(4, h(), f("s", @"1"), 1.5)')
    assert_equal(a.arg_count(), 4)
    assert_equal(String(a.arg(2)), 'f("s", @"1")')
    assert_true(a.arg(1) != Attr.word("h"))
    assert_true(a.copy() == a)
    assert_true(a != Attr.app("vec", [Attr.int(4)]))
    assert_equal(
        String(Type.app("vec", [Attr.int(4), Attr.word("i32")])), "vec(4, i32)"
    )


def sample() -> Module:
    var here = LocRef(0)
    var k = Func("k").block(Block("e").op(Op("ret", here)))
    var m = Module()
    var inner = NestedModule("inner")
    inner.dialects = ["toy"]
    inner.items = [Item.func(k.copy())]
    var i = m.add_nested(inner^)
    var dev = NestedModule("dev")
    var empty = m.add_nested(NestedModule(""))
    dev.items = [Item.module(i), Item.func(k^), Item.module(empty)]
    m.items = [Item.module(m.add_nested(dev^))]
    return m^


def test_modules_compare_by_their_trees() raises:
    var m = sample()
    assert_true(m == m.copy())
    assert_equal(len(m.tables()), 4)
    assert_equal(m.tables()[0], OWN)
    # The same tree, with its nested modules kept in another order.
    var other = Module()
    var dev = NestedModule("dev")
    var d = other.add_nested(NestedModule("placeholder"))
    var empty = other.add_nested(NestedModule(""))
    var inner = NestedModule("inner")
    inner.dialects = ["toy"]
    inner.items = [
        Item.func(Func("k").block(Block("e").op(Op("ret", LocRef(0)))))
    ]
    var i = other.add_nested(inner^)
    dev.items = [
        Item.module(i),
        Item.func(Func("k").block(Block("e").op(Op("ret", LocRef(0))))),
        Item.module(empty),
    ]
    other.nested[d] = dev^
    other.items = [Item.module(d)]
    assert_true(m == other)
    _ = other.nested[d].items.pop()
    assert_true(m != other)


def nested_body() -> Body:
    var body = Body()
    var deep = body.add_region(Region([Block("d").op(Op("y", LocRef(2)))]))
    var r = body.add_region(
        Region([Block("r").op(Op("x", LocRef(1)).region(deep))]).with_kind(
            "toy.graph"
        )
    )
    body.blocks = [
        Block("e")
        .op(Op("toy.nest", LocRef(0)).region(r))
        .op(Op("ret", LocRef(0)))
    ]
    return body^


def test_a_walk_visits_regions_in_order_depth_first() raises:
    var body = nested_body()
    var kinds = String()
    for p in body.parts():
        kinds += "R" if p.kind == REGION else ("B" if p.kind == BLOCK else "O")
    assert_equal(kinds, "BORBORBOO")
    assert_true(body == body.copy())
    # The same tree with its regions kept in the other order.
    var other = Body()
    var r = other.add_region(Region([]))
    var deep = other.add_region(Region([Block("d").op(Op("y", LocRef(2)))]))
    other.inner[r] = Region(
        [Block("r").op(Op("x", LocRef(1)).region(deep))]
    ).with_kind("toy.graph")
    other.blocks = [
        Block("e")
        .op(Op("toy.nest", LocRef(0)).region(r))
        .op(Op("ret", LocRef(0)))
    ]
    assert_true(body == other)
    other.inner[deep].blocks[0].ops[0].loc = LocRef(3)
    assert_true(body != other)


comptime DEPTH = 1_000_000


def test_a_million_levels_copy_compare_and_print() raises:
    # An attribute of DEPTH applications of h, built node by node.
    var nodes = List[AttrNode](capacity=DEPTH + 1)
    for d in range(DEPTH):
        nodes.append(AttrNode(APP, "h", 1, DEPTH + 1 - d))
    nodes.append(AttrNode(0, "x", 0, 1))
    var a = Attr(nodes^)
    var b = a.copy()
    assert_true(a == b)
    b.nodes[DEPTH].text = "y"
    assert_true(a != b)
    var text = String(a)
    assert_equal(text.byte_length(), 3 * DEPTH + 1)
    # A body whose regions each hold the next, DEPTH deep.
    var body = Body()
    for d in range(DEPTH):
        var op = Op("toy.nest", LocRef(0))
        if d + 1 < DEPTH:
            op = op^.region(d + 1)
        _ = body.add_region(Region([Block("e").op(op^)]))
    body.blocks = [Block("e").op(Op("toy.nest", LocRef(0)).region(0))]
    var copy = body.copy()
    assert_true(body == copy)
    copy.inner[DEPTH - 1].blocks[0].ops[0].loc = LocRef(1)
    assert_true(body != copy)
    assert_equal(len(body.parts()), 3 * DEPTH + 2)
    # A module whose nested modules each hold the next, DEPTH deep.
    var m = Module()
    for d in range(DEPTH):
        var nm = NestedModule("m")
        if d + 1 < DEPTH:
            nm.items = [Item.module(d + 1)]
        _ = m.add_nested(nm^)
    m.items = [Item.module(0)]
    var mc = m.copy()
    assert_true(m == mc)
    assert_equal(len(m.tables()), DEPTH + 1)
    mc.nested[DEPTH - 1].name = "n"
    assert_true(m != mc)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
