"""Decodes what the grammar leaves generic (`lean/Koan/Text/Grammar.lean`,
"Reading a text"): the port of funk's `text/decode.rs`.

Each item is decoded from its kind, each type through the registry, and each
op from its name, its attributes and the types of its operands and results,
found where those values are defined in the function. A text that follows
the grammar but does not decode is not a module: it is a parse error with a
position (ADR-2026-10-29-2014). Successor arguments are not decoded: one that
the function does not define is a validation error.

The blocks and ops of a body are walked in depth-first order, which is the
order of the text and of their positions. Nested modules are decoded with
their bodies waiting on a stack, each item whole before the next, depth
first, as the spec's decoder does.
"""

from monk_ir.ir.aggregate import AggregateDecoded, decode_aggregate
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import BLOCK, OP, Body, Def
from monk_ir.ir.extern_decl import Extern
from monk_ir.ir.globals import EXPORTED, INTERNAL, GlobalDecoded, decode_global
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.module import (
    DialectItem,
    Func,
    Item,
    Module,
    NestedModule,
    trim_attrs,
)
from monk_ir.ir.names import is_dialect_word
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import OpTypes, TypeCheck
from monk_ir.text.chars import print_symbol
from monk_ir.text.errors import ParseError, TextPos
from monk_ir.text.syntax import (
    NO_BODY,
    BodyPos,
    DefPos,
    PosAttr,
    PosDef,
    PosType,
    SItem,
    SModule,
)

comptime NOT_A_PIECE = (
    "not a piece of a global's initializer, which is written units(U, ...),"
    " zeros(N), addr(@s) or addr(@s, K), each number but a unit at most"
    " 2^64 - 1 and K not 0"
)
comptime NOT_A_FIELD = (
    "not a field of an aggregate's layout, which is written field(offset,"
    " type) or field(offset, type, count), each number at most 2^64 - 1"
)


def err(pos: TextPos, var reason: String) -> ParseError:
    """The error `reason` at `pos`."""
    return ParseError(pos, reason^)


def decode_module(var s: SModule, reg: Registry) raises ParseError -> Module:
    """Decodes a module read by the grammar."""
    var m = Module()
    m.dialects = s.dialects.copy()
    m.target = s.target.copy()
    for e in s.layout:
        var entry = MemLayout.decode(e.ty)
        if not entry:
            raise err(
                e.pos,
                String(
                    e.ty,
                    " is not an entry of the data layout, which is written",
                    " memory(N, unit(U), pointer(P), little or big), then",
                    " align(A) and nonintegral if given",
                ),
            )
        m.layout.append(entry.value().copy())
    decode_items(s, reg, m)
    m.locs = s.locs.copy()
    return m^


@fieldwise_init
struct ItemsFrame(Copyable, ImplicitlyCopyable, Movable):
    """A body of items being decoded: where its syntax is, the next item,
    and the symbol table that gets its items."""

    var source: Int
    """NO_BODY for the module's own items, or an index into `bodies`."""
    var next: Int
    var table: Int
    """-1 for the module's own items, or an index into `m.nested`."""


def push_item(mut m: Module, table: Int, var item: Item):
    """Adds `item` at the end of the symbol table `table`."""
    if table < 0:
        m.items.append(item^)
    else:
        m.nested[table].items.append(item^)


def decode_items(s: SModule, reg: Registry, mut m: Module) raises ParseError:
    """Decodes the items in order, each at any depth: the bodies that
    enclose the one being decoded wait on a stack."""
    var todo: List[ItemsFrame] = [ItemsFrame(NO_BODY, 0, -1)]
    while len(todo) > 0:
        var top = todo[len(todo) - 1]
        var count = len(s.items) if top.source == NO_BODY else len(
            s.bodies[top.source]
        )
        if top.next >= count:
            _ = todo.pop()
            continue
        todo[len(todo) - 1].next += 1
        var si: SItem
        if top.source == NO_BODY:
            si = s.items[top.next].copy()
        else:
            si = s.bodies[top.source][top.next].copy()
        if si.kind == "func":
            var first: Optional[TextPos] = None
            if si.items != NO_BODY and len(s.bodies[si.items]) > 0:
                first = s.bodies[si.items][0].kind_pos
            push_item(m, top.table, Item.func(func_item(si, first, reg)))
        elif si.kind == "extern":
            push_item(m, top.table, Item.extern_(extern_item(si, reg)))
        else:
            plain_header(si)
            if si.kind == "module":
                if len(si.params) > 0:
                    raise err(
                        si.params[0].pos.name, "a module has no parameters"
                    )
                if len(si.results) > 0:
                    raise err(si.results[0].pos, "a module has no results")
                if len(si.attrs) > 0:
                    raise err(si.attrs[0].pos, "a module has no attributes")
                if si.items == NO_BODY and len(si.blocks.blocks) > 0:
                    raise err(
                        si.kind_pos, "a module's body holds items, not blocks"
                    )
                var n = NestedModule(si.name)
                n.dialects = si.dialects.copy()
                n.target = si.target.copy()
                var idx = m.add_nested(n^)
                push_item(m, top.table, Item.module(idx))
                if si.items != NO_BODY:
                    todo.append(ItemsFrame(si.items, 0, idx))
            elif si.kind == "aggregate":
                push_item(m, top.table, aggregate_item(si, reg))
            elif si.kind == "global":
                push_item(m, top.table, global_item(si))
            elif is_dialect_word(si.kind):
                push_item(m, top.table, Item.dialect(dialect_item(si, reg)))
            else:
                raise err(
                    si.kind_pos,
                    String(
                        "unknown item kind ",
                        si.kind,
                        ": the kinds are func, module, aggregate, global,",
                        " extern and the words of dialects",
                    ),
                )


def body_is_empty(s: SItem) -> Bool:
    """Whether the item's body is empty: no blocks and no items."""
    return s.items == NO_BODY and len(s.blocks.blocks) == 0


def plain_header(s: SItem) raises ParseError:
    """The header of an item other than a `func` or an `extern`
    (`plainHeader`): no parameter carries attributes, the parameters do not
    end in `...`, and no result that a comma follows carries attributes."""
    for attrs in s.param_attrs:
        if len(attrs) > 0:
            raise err(
                attrs[0].pos,
                "only a func's or an extern's parameters carry attributes",
            )
    if s.variadic:
        raise err(
            s.variadic.value(),
            "only a func's or an extern's parameters end in ...",
        )
    for attrs in s.result_attrs:
        if len(attrs) > 0:
            raise err(
                attrs[0].pos,
                "only a func's or an extern's results carry attributes",
            )


def sig_attrs(lists: List[List[PosAttr]]) -> List[List[Attr]]:
    """The attributes of each parameter or result, without their positions,
    with the empty lists at the end left out."""
    var out = List[List[Attr]]()
    for l in lists:
        var as_ = List[Attr]()
        for a in l:
            as_.append(a.attr.copy())
        out.append(as_^)
    return trim_attrs(out^)


def no_signature(s: SItem, what: StringSpan) raises ParseError:
    """An item of a core kind that has no signature, `what` it is: an error
    at its first parameter or result, if it has one."""
    if len(s.params) > 0:
        raise err(s.params[0].pos.name, String(what, " has no parameters"))
    if len(s.results) > 0:
        raise err(s.results[0].pos, String(what, " has no results"))


def attrs_and_positions(s: SItem) -> Tuple[List[Attr], List[TextPos]]:
    """The item's attributes, and where each stands."""
    var attrs = List[Attr]()
    var positions = List[TextPos]()
    for a in s.attrs:
        attrs.append(a.attr.copy())
        positions.append(a.pos)
    return (attrs^, positions^)


struct TypeOk(Copyable, Movable):
    """Whether a field's type decodes through a registry."""

    var reg: Registry

    def __init__(out self, reg: Registry):
        self.reg = reg.copy()


def aggregate_item(s: SItem, reg: Registry) raises ParseError -> Item:
    """An aggregate's layout (`decodeAggregate`, ADR-2026-11-16-1546): no
    parameters or results, an empty body, and attributes that decode, each
    field's type through the registry."""
    no_signature(s, "an aggregate")
    if len(s.attrs) >= 3 and not body_is_empty(s):
        raise err(s.kind_pos, "an aggregate has an empty body")
    var ap = attrs_and_positions(s)
    var positions = ap[1].copy()

    def at(i: Int) {imm positions, imm s} -> TextPos:
        return positions[i] if i < len(positions) else s.kind_pos

    def type_ok(t: Type) {imm reg} -> Bool:
        match reg.check_type(t):
            case .malformed(_):
                return False
            case _:
                return True

    var d = decode_aggregate(s.name, ap[0], type_ok)
    match d:
        case .ok(a):
            return Item.aggregate(a.copy())
        case .err(f):
            match f:
                case .header():
                    raise err(
                        s.kind_pos,
                        String(
                            (
                                "an aggregate's layout writes memory(N),"
                                " size(S) and"
                            ),
                            " align(A), then its fields",
                        ),
                    )
                case .memory():
                    raise err(
                        at(0),
                        (
                            "an aggregate's layout writes memory(N) first, N at"
                            " most 2^64 - 1"
                        ),
                    )
                case .size():
                    raise err(
                        at(1),
                        (
                            "an aggregate's layout writes size(S) second, S at"
                            " most 2^64 - 1"
                        ),
                    )
                case .align():
                    raise err(
                        at(2),
                        (
                            "an aggregate's layout writes align(A) third, A at"
                            " most 2^64 - 1"
                        ),
                    )
                case .field(i):
                    raise err(at(i + 3), NOT_A_FIELD)


def global_item(s: SItem) raises ParseError -> Item:
    """A global (`decodeGlobal`, ADR-2026-11-09-1546): no parameters or
    results, an empty body, and attributes that decode."""
    no_signature(s, "a global")
    if not body_is_empty(s):
        raise err(s.kind_pos, "a global has an empty body")
    var ap = attrs_and_positions(s)
    var positions = ap[1].copy()

    def at(i: Int) {imm positions, imm s} -> TextPos:
        return positions[i] if i < len(positions) else s.kind_pos

    match decode_global(s.name, ap[0]):
        case .ok(g):
            return Item.global_(g.copy())
        case .err(f):
            match f:
                case .header():
                    raise err(
                        s.kind_pos,
                        String(
                            "a global writes size(S) and align(A), then const,",
                            " export and its initializer",
                        ),
                    )
                case .memory():
                    raise err(
                        at(0),
                        String(
                            (
                                "a global writes memory(N) first, N from 1 to"
                                " 2^64 - 1,"
                            ),
                            " and no memory for memory 0",
                        ),
                    )
                case .size(i):
                    raise err(
                        at(i),
                        (
                            "a global writes size(S) after its memory, S at"
                            " most 2^64 - 1"
                        ),
                    )
                case .align(i):
                    raise err(
                        at(i),
                        (
                            "a global writes align(A) after its size, A at most"
                            " 2^64 - 1"
                        ),
                    )
                case .piece(i):
                    raise err(at(i), NOT_A_PIECE)


def dialect_item(s: SItem, reg: Registry) raises ParseError -> DialectItem:
    """An item of a dialect's kind (`decodeDialectItem`): its body is empty,
    and its result types, then its parameters' types, decode. Its attributes
    stay as the text writes them."""
    if not body_is_empty(s):
        raise err(s.kind_pos, "an item of a dialect's kind has an empty body")
    for r in s.results:
        decode_type(reg, r.ty, r.pos)
    for p in s.params:
        decode_type(reg, p.def_.ty, p.pos.ty)
    var item = DialectItem(s.kind, s.name)
    for p in s.params:
        item.params.append(p.def_.copy())
    for r in s.results:
        item.results.append(r.ty.copy())
    for a in s.attrs:
        item.attrs.append(a.attr.copy())
    return item^


def func_item(
    s: SItem, first_item: Optional[TextPos], reg: Registry
) raises ParseError -> Func:
    """An item of kind `func` (`decodeFuncItem`): the attributes after its
    last result are that result's, and its parameters may end in `...`.
    `first_item` is where the first item of its body stands, when its body
    holds items."""
    if len(s.results) == 0 and len(s.attrs) > 0:
        raise err(s.attrs[0].pos, "a func with no results has no attributes")
    var result_attrs = s.result_attrs.copy()
    result_attrs.append(s.attrs.copy())
    if s.items != NO_BODY:
        if len(s.dialects) > 0:
            raise err(
                s.kind_pos, "a func's body holds blocks, not a dialect set"
            )
        if first_item:
            raise err(
                first_item.value(), "a func's body holds blocks, not items"
            )
    var f = Func(s.name)
    f.linkage = EXPORTED if s.exported else INTERNAL
    f.body = s.blocks.copy()
    f.param_attrs = sig_attrs(s.param_attrs)
    f.result_attrs = sig_attrs(result_attrs)
    f.variadic = Bool(s.variadic)
    return decode_func(f^, s.params, s.results, s.at, reg)


def extern_item(s: SItem, reg: Registry) raises ParseError -> Extern:
    """An external declaration (`decodeExternItem`, ADR-2026-11-09-1547): its
    body is empty, the attributes after its last result are that result's,
    and its signature decodes as a function's with no blocks."""
    if not body_is_empty(s):
        raise err(s.kind_pos, "an extern has an empty body")
    if len(s.results) == 0 and len(s.attrs) > 0:
        raise err(s.attrs[0].pos, "an extern with no results has no attributes")
    var result_attrs = s.result_attrs.copy()
    result_attrs.append(s.attrs.copy())
    var f = Func(s.name)
    f.param_attrs = sig_attrs(s.param_attrs)
    f.result_attrs = sig_attrs(result_attrs)
    f.variadic = Bool(s.variadic)
    var d = decode_func(f^, s.params, s.results, BodyPos(), reg)
    var e = Extern(d.name)
    e.params = d.params.copy()
    e.results = d.results.copy()
    e.param_attrs = d.param_attrs.copy()
    e.result_attrs = d.result_attrs.copy()
    e.variadic = d.variadic
    e.nocallback = s.nocallback
    return e^


def decode_type(reg: Registry, t: Type, pos: TextPos) raises ParseError:
    """Decodes the type `t`, which stands at `pos` (`decodeType`): a type
    that the registry calls malformed does not decode."""
    match reg.check_type(t):
        case .malformed(reason):
            raise err(pos, String("type ", t, " does not decode: ", reason))
        case _:
            return


def define(
    mut types: Dict[String, Type], reg: Registry, d: Def, at: DefPos
) raises ParseError:
    """Defines the value `d`, whose parts stand at `at`."""
    decode_type(reg, d.ty, at.ty)
    if d.name in types:
        raise err(at.name, String("value %", d.name, " is defined twice"))
    types[d.name] = d.ty.copy()


def decode_func(
    var f: Func,
    params: List[PosDef],
    results: List[PosType],
    at: BodyPos,
    reg: Registry,
) raises ParseError -> Func:
    """Decodes a function whose body the grammar read: `f` with these
    parameters and results. Its definitions, at any depth, are checked
    before its ops."""
    var types = Dict[String, Type]()
    for r in results:
        decode_type(reg, r.ty, r.pos)
    for p in params:
        define(types, reg, p.def_, p.pos)
    var parts = f.body.parts()
    var d = 0
    for part in parts:
        if part.kind == BLOCK:
            for x in f.body.block_at(part.region, part.block).params:
                define(types, reg, x, at.defs[d])
                d += 1
        elif part.kind == OP:
            for x in f.body.op_at(part).results:
                define(types, reg, x, at.defs[d])
                d += 1
    var o = 0
    var operand = 0
    for part in parts:
        if part.kind != OP:
            continue
        var op = f.body.op_at(part)
        var name_pos = at.ops[o]
        o += 1
        var spec = reg.op(op.name)
        if not spec:
            raise err(name_pos, String("unknown op ", op.name))
        var operand_types = List[Type]()
        for x in op.operands:
            var pos = at.operands[operand]
            operand += 1
            var t = types.get(x)
            if not t:
                raise err(
                    pos,
                    String(
                        "value %",
                        x,
                        " is not defined in ",
                        print_symbol(f.name),
                    ),
                )
            operand_types.append(t.value().copy())
        var result_types = List[Type]()
        for r in op.results:
            result_types.append(r.ty.copy())
        var op_types = OpTypes(op.attrs.copy(), operand_types^, result_types^)
        ref s = spec.value()
        try:
            _ = s.decode(s.name, op_types)
        except e:
            raise err(name_pos, String("op ", op.name, " does not decode: ", e))
    for p in params:
        f.params.append(p.def_.copy())
    for r in results:
        f.results.append(r.ty.copy())
    return f^
