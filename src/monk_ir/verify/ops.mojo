"""The rules of an op (`Func.OpValid` in
`lean/Koan/Validation/Rules.lean`), and of an op inside a region of an op
(`Func.InnerOpValid`). The port of funk's `verify/ops.rs`.

An op at index `i` of block `b` of a function's body is valid when it is
registered, and its attributes, operand types and result types decode
through its registration; it is a terminator exactly when it is the last op
of its block, with as many successors as its registration says and none if
it is not a terminator; each successor is valid; each value it uses is in
scope; each symbol it refers to names a function; its dialect's own rule
holds; its location reference is a key of the location table; and its
regions have the kinds that its registration states, each registered, and
each obeys the rule of its kind (`Func.RegionsValid`, ADR-2026-11-10-1941).

An op inside a region of an op obeys the same rules but three, which the
rule of its region's kind decides: where it stands in its block, where its
successors go, and which values it may use. Its successors' labels are
still names, and the values they pass are defined in the function.
"""

from std.collections import Dict, Set

from monk_ir.ir.attr import Type
from monk_ir.ir.body import Block, Op, Succ
from monk_ir.ir.module import Func
from monk_ir.ir.names import is_name, is_word
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import FuncContext, OpContext, OpShape, OpTypes
from monk_ir.text.chars import print_symbol, quote
from monk_ir.verify.cfg import Cfg
from monk_ir.verify.diagnostic import Diagnostic

comptime PARAM = 0
"""A value defined as a parameter of the function."""
comptime ARG = 1
"""A value defined as an argument of a block."""
comptime RESULT = 2
"""A value defined as a result of an op."""


@fieldwise_init
struct Site(Copyable, Movable):
    """Where a value is defined (`DefSite`): a parameter, an argument of a
    block, or a result of the op at an index of a block."""

    var kind: Int
    """PARAM, ARG or RESULT."""
    var label: String
    """The label of the block, for an argument or a result."""
    var index: Int
    """The index of the op in its block, for a result."""


struct Sites(Movable):
    """Where each value is defined among the top-level blocks
    (`Defines`)."""

    var index: Dict[String, Int]
    """The index in `lists` of each value's sites."""
    var lists: List[List[Site]]
    """The sites of each value, in the order defined."""

    def __init__(out self):
        """No sites."""
        self.index = Dict[String, Int]()
        self.lists = List[List[Site]]()

    def add(mut self, name: String, var site: Site):
        """Adds a site of the value `name`."""
        var i = self.index.get(name)
        if i:
            self.lists[i.value()].append(site^)
        else:
            self.index[name] = len(self.lists)
            self.lists.append([site^])


struct Scope(Movable):
    """What the rules of a function's ops look up in it."""

    var cfg: Cfg
    """The function's control-flow graph."""
    var blocks: Dict[String, Int]
    """The index of the first top-level block with each label."""
    var types: Dict[String, Type]
    """The type of each value: its first definition, at any depth
    (`typeOf`)."""
    var sites: Sites
    """Where each value is defined among the top-level blocks."""

    def __init__(
        out self,
        var cfg: Cfg,
        var blocks: Dict[String, Int],
        var types: Dict[String, Type],
        var sites: Sites,
    ):
        """The scope of a function."""
        self.cfg = cfg^
        self.blocks = blocks^
        self.types = types^
        self.sites = sites^


def check_op(
    s: Scope,
    f: Func,
    ocx: OpContext,
    fcx: FuncContext,
    locs: Set[UInt32],
    reg: Registry,
    b: Block,
    i: Int,
    mut out: List[Diagnostic],
):
    """Checks the op at `i` of the top-level block `b` of `f`."""
    ref op = b.ops[i]
    for su in op.succs:
        check_succ(s, f, b, i, su, out)
    for x in op.operands:
        if x in s.types:
            check_scope(s, f, b, i, x, out)
    for su in op.succs:
        for x in su.args:
            if x in s.types:
                check_scope(s, f, b, i, x, out)
    check_general(s, f, ocx, fcx, locs, reg, b, i, True, out)


def check_inner(
    s: Scope,
    f: Func,
    ocx: OpContext,
    fcx: FuncContext,
    locs: Set[UInt32],
    reg: Registry,
    b: Block,
    i: Int,
    mut out: List[Diagnostic],
):
    """The rules of an op inside a region of an op: those that hold
    whatever the kind of its region (`Func.InnerOpValid`)."""
    for su in b.ops[i].succs:
        if not is_name(su.label):
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "successor label ",
                        quote(su.label),
                        " is not one or more name characters",
                    ),
                )
            )
        check_succ_args(s, f, b, i, su, out)
    check_general(s, f, ocx, fcx, locs, reg, b, i, False, out)


def check_general(
    s: Scope,
    f: Func,
    ocx: OpContext,
    fcx: FuncContext,
    locs: Set[UInt32],
    reg: Registry,
    b: Block,
    i: Int,
    place: Bool,
    mut out: List[Diagnostic],
):
    """The rules of an op that hold in every region: its location, its
    operand and result types through its registration, its count of
    successors, the symbols it refers to, its dialect's own rule and its
    regions; and, when `place`, for an op of a function's body, that it is
    a terminator exactly when it is the last op of its block."""
    ref op = b.ops[i]
    check_region_kinds(f, fcx, reg, b, i, out)
    if op.loc.value not in locs:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "location reference ",
                    op.loc,
                    " is not in the location table",
                ),
            )
        )
    var operand_types = List[Type]()
    for x in op.operands:
        var t = s.types.get(x)
        if t:
            operand_types.append(t.value().copy())
        else:
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String("operand %", x, " is not defined in the function"),
                )
            )
    var spec = reg.op(op.name)
    if not spec:
        out.append(
            Diagnostic.at_op(
                f.name, b, i, String("op ", op.name, " is not registered")
            )
        )
        return
    if len(operand_types) != len(op.operands):
        return
    ref sp = spec.value()
    var result_types = List[Type]()
    for d in op.results:
        result_types.append(d.ty.copy())
    var types = OpTypes(op.attrs.copy(), operand_types^, result_types^)
    var shape: OpShape
    try:
        shape = sp.decode(sp.name, types)
    except why:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "op ", op.name, " does not match its registration: ", why
                ),
            )
        )
        return
    if place:
        check_place(f, b, i, shape, out)
    check_counts(f, b, i, shape, out)
    for index in range(len(shape.symbols)):
        ref g = shape.symbols[index]
        if index in shape.callee_refs and g in ocx.symbols.externs:
            continue
        if not ocx.symbols.func_type(g):
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "op ",
                        op.name,
                        " refers to ",
                        print_symbol(g),
                        ", which names no function",
                    ),
                )
            )
    try:
        sp.check(sp.name, ocx, types)
    except why:
        out.append(Diagnostic.at_op(f.name, b, i, String(why)))
    var same = len(op.regions) == len(shape.regions)
    if same:
        for k in range(len(op.regions)):
            var kind = f.body.region_kind(op.regions[k])
            if not kind or kind.value() != shape.regions[k]:
                same = False
                break
    if not same:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "the regions of ",
                    op.name,
                    " are not of the kinds that its registration states",
                ),
            )
        )


def check_place(
    f: Func, b: Block, i: Int, shape: OpShape, mut out: List[Diagnostic]
):
    """An op of a function's body is a terminator exactly when it is the
    last op of its block."""
    var last = i + 1 == len(b.ops)
    if shape.terminator and not last:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    b.ops[i].name,
                    " ends a block, and is not the last op of ^",
                    b.label,
                ),
            )
        )
    if not shape.terminator and last:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String("block ^", b.label, " does not end with a terminator"),
            )
        )


def check_counts(
    f: Func, b: Block, i: Int, shape: OpShape, mut out: List[Diagnostic]
):
    """An op has as many successors as its registration says, and none when
    it is not a terminator."""
    ref op = b.ops[i]
    if len(op.succs) != shape.successors:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    op.name,
                    " has ",
                    len(op.succs),
                    " successors, and its registration says ",
                    shape.successors,
                ),
            )
        )
    if not shape.terminator and len(op.succs) > 0:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    op.name,
                    (
                        " is not a terminator, and only terminators have"
                        " successors"
                    ),
                ),
            )
        )


def check_region_kinds(
    f: Func,
    fcx: FuncContext,
    reg: Registry,
    b: Block,
    i: Int,
    mut out: List[Diagnostic],
):
    """Each region of an op that names a kind names a word that a dialect
    registers, and obeys its kind's rule (`Func.RegionsValid`). These hold
    whether or not the op decodes; that the kinds are those its
    registration states is checked once it does. A region of the core's
    kind names no kind, and no registration states it."""
    ref op = b.ops[i]
    for r in op.regions:
        var kind = f.body.region_kind(r)
        if not kind:
            continue
        ref k = kind.value()
        if not is_word(k):
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "a region of ",
                        op.name,
                        " is of kind ",
                        quote(k),
                        ", which is not a word",
                    ),
                )
            )
            continue
        var spec = reg.region_kind(k)
        if not spec:
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "a region of ",
                        op.name,
                        " is of kind ",
                        k,
                        ", which no dialect registers",
                    ),
                )
            )
            continue
        ref sp = spec.value()
        try:
            sp.check(k, fcx, f, r)
        except why:
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "a region of ",
                        op.name,
                        " breaks the rule of its kind ",
                        k,
                        ": ",
                        why,
                    ),
                )
            )


def check_succ(
    s: Scope, f: Func, b: Block, i: Int, su: Succ, mut out: List[Diagnostic]
):
    """A successor names a block other than the entry, and passes one value
    of the right type for each of that block's arguments (`SuccValid`).
    Each argument that is not defined is a use out of scope, whatever the
    block; it has no type either, so it breaks `SuccValid` too, and the
    message shows it by its name."""
    ref blocks = f.body.blocks
    if len(blocks) > 0 and blocks[0].label == su.label:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String("no branch may go to the entry block ^", su.label),
            )
        )
    check_succ_args(s, f, b, i, su, out)
    var target = s.blocks.get(su.label)
    if not target:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "successor ^", su.label, " is not a block of the function"
                ),
            )
        )
        return
    ref params = blocks[target.value()].params
    var same = len(su.args) == len(params)
    var shown = String()
    for k in range(len(su.args)):
        if k > 0:
            shown += ", "
        var t = s.types.get(su.args[k])
        if t:
            shown += String(t.value())
            if same and t.value() != params[k].ty:
                same = False
        else:
            shown += String("%", su.args[k])
            same = False
    if not same:
        var wanted = String()
        for k in range(len(params)):
            if k > 0:
                wanted += ", "
            wanted += String(params[k].ty)
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "successor ^",
                    su.label,
                    " passes (",
                    shown,
                    ") but the block takes (",
                    wanted,
                    ")",
                ),
            )
        )


def check_succ_args(
    s: Scope, f: Func, b: Block, i: Int, su: Succ, mut out: List[Diagnostic]
):
    """Each value that a successor passes is defined in the function."""
    for a in su.args:
        if a not in s.types:
            out.append(
                Diagnostic.at_op(
                    f.name,
                    b,
                    i,
                    String(
                        "successor argument %",
                        a,
                        " is not defined in the function",
                    ),
                )
            )


def check_scope(
    s: Scope, f: Func, b: Block, i: Int, x: String, mut out: List[Diagnostic]
):
    """A use is in scope: defined among the function's top-level blocks,
    and each definition dominates the use (`InScope`, `DominatesUse`)."""
    ref here = b.label
    var found = s.sites.index.get(x)
    if not found:
        out.append(
            Diagnostic.at_op(
                f.name,
                b,
                i,
                String(
                    "%",
                    x,
                    " is defined inside a region, and is not in scope here",
                ),
            )
        )
        return
    for site in s.sites.lists[found.value()]:
        var why: Optional[String] = None
        if site.kind == ARG:
            if not s.cfg.dominates(site.label, here):
                why = String(
                    "%",
                    x,
                    " is an argument of ^",
                    site.label,
                    ", which does not dominate ^",
                    here,
                )
        elif site.kind == RESULT:
            if site.label == here:
                if site.index >= i:
                    why = String("%", x, " is used before it is defined")
            elif not s.cfg.dominates(site.label, here):
                why = String(
                    "%",
                    x,
                    " is defined in ^",
                    site.label,
                    ", which does not dominate ^",
                    here,
                )
        if why:
            out.append(Diagnostic.at_op(f.name, b, i, why.value()))
