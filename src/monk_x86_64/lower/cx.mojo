"""What an op's lowering sees of its function, and where it writes: the
context of funk's `lower/mod.rs`, with `Unlowered` and the type of a
lowering. It imports no op family, so that every family file imports it.

An `i128` is a pair of eightbytes in two slots, and each op lowers it
through a pair of registers, `%rax` for its low half and `%rdx` for its
high one unless the op says otherwise
(`docs/decisions/x86-64-backend-lowering.md#lowering-i128`).
"""

from std.collections import Dict, Set
from std.memory import ArcPointer

from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.attr import Type
from monk_ir.ir.body import Def, Op
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.module import Func
from monk_ir.verify.diagnostic import Diagnostic

from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.frame import Frame
from monk_x86_64.lower.callee import Callee, Layouts
from monk_x86_64.lower.places import Places
from monk_x86_64.lower.realise import realised
from monk_x86_64.lower.scripted import Items, ScriptedCalls
from monk_x86_64.lower.stack import Function
from monk_x86_64.width import PAIR, Class, lowered


__union Unlowered(Copyable, Equatable, Movable, Writable):
    """Why an op was not lowered."""

    case reported()
    """A value it uses or defines has a width that the backend does not
    lower, which is already reported where the value is defined."""
    case why(String)
    """Why, for a diagnostic at the op."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes why, or that it is already reported."""
        match self:
            case .reported():
                writer.write("reported")
            case .why(w):
                writer.write(w)


def why(e: Error) -> Unlowered:
    """The reason that `e` gives, for a diagnostic at the op: what funk's
    `From<String> for Unlowered` does."""
    return Unlowered.why(String(e))


comptime Lower = def(mut Cx, Op) thin raises Unlowered -> None
"""How one op is lowered: its code goes to `cx.asm`, or it raises why
not. A thin function pointer takes its context as `mut`, as funk's
`fn(&mut Cx, &Op)` does."""


struct Cx(Movable):
    """What an op's lowering sees of its function, and where it writes."""

    var asm: Asm
    """The function's code so far."""
    var frame: Frame
    """The function's frame."""
    var widths: Dict[String, Optional[UInt32]]
    """The width of each value defined so far; `None` when the backend
    does not lower it."""
    var classes: Dict[String, Class]
    """The class of each value defined so far: how it passes to and from a
    function."""
    var func: Int
    """The index of the function in its module, which its labels hold."""
    var params: Dict[String, List[Def]]
    """The arguments of each block, by label."""
    var next: Optional[String]
    """The label of the block after the one being lowered, if any."""
    var locals: Int
    """How many local labels the function has made so far."""
    var observe_memory: Bool
    """Whether a linked C observer records volatile accesses and stack lifetimes."""
    var scripted: Optional[ScriptedCalls]
    """Whether external calls go to the test observer's private symbols."""
    var provenance: Optional[Items]
    """The item ordinals that the provenance observer names, when the
    scripted test build tracks pointer provenance."""
    var callees: ArcPointer[Dict[String, Callee]]
    """First-definition symbol resolution, shared by all function
    lowerings."""
    var stack: Function
    """Stack facts collected from emitted calls."""
    var helpers: List[Bool]
    """The runtime helpers that this function calls."""
    var layout: List[MemLayout]
    """The module's data layout."""
    var places: ArcPointer[Places]
    """The fields of the module's aggregates' layouts, placed."""
    var looping: Set[String]
    """The labels of the blocks on a cycle of branches, when the function
    has an `alloca` or a call, which may make an `sret` slot
    (`looping.looping`)."""
    var results: List[Type]
    """The function's result types, which a proper tail call's callee
    returns."""
    var incoming: Int32
    """The padded bytes of stack arguments that the function's own caller
    passed above its return address, which a proper tail call's arguments
    must fit (`docs/decisions/x86-64-backend-tail-calls.md`)."""
    var block: String
    """The label of the block being lowered."""
    var layouts: ArcPointer[Layouts]
    """The module's aggregates' layouts, by which a call's marked extra
    operands pass (#53's stage 7b)."""

    def __init__(
        out self,
        func: Int,
        var frame: Frame,
        callees: ArcPointer[Dict[String, Callee]],
        var stack: Function,
        var helpers: List[Bool],
        var layout: List[MemLayout],
        places: ArcPointer[Places],
        var looping: Set[String],
        var results: List[Type],
        incoming: Int32,
        layouts: ArcPointer[Layouts],
        var scripted: Optional[ScriptedCalls] = None,
        observe_memory: Bool = False,
        provenance: Optional[Items] = None,
    ):
        """The context of the `func`-th function, with its frame, before
        any value is defined or any block lowered."""
        self.asm = Asm()
        self.frame = frame^
        self.widths = Dict[String, Optional[UInt32]]()
        self.classes = Dict[String, Class]()
        self.func = func
        self.params = Dict[String, List[Def]]()
        self.next = None
        self.locals = 0
        self.callees = callees
        self.scripted = scripted^
        self.observe_memory = observe_memory
        self.provenance = provenance
        self.stack = stack^
        self.helpers = helpers^
        self.layout = layout^
        self.places = places
        self.looping = looping^
        self.results = results^
        self.incoming = incoming
        self.layouts = layouts
        self.block = String()

    def width(self, name: String) raises Unlowered -> UInt32:
        """The width of the value `name`, one of the supported widths. A
        lowering looks a value's width up before it relies on it."""
        var w = self.widths.get(name)
        if not w:
            raise Unlowered.why(String("%", name, " is not defined"))
        var known = w.value()
        if not known:
            raise Unlowered.reported()
        return known.value()

    def class_(self, name: String) raises Unlowered -> Class:
        """The class of the value `name`, one that the backend lowers: SSE
        for a float, a pair for an `i128`, and one INTEGER eightbyte
        otherwise."""
        _ = self.width(name)
        return self.classes.get(name).or_else(Class.Int)

    def slot(self, name: String) raises Unlowered -> Mem:
        """The slot of the value `name`."""
        var s = self.frame.slot(name)
        if not s:
            raise Unlowered.why(String("%", name, " is not defined"))
        return s.value()

    def load(mut self, reg: Reg, name: String) raises Unlowered:
        """Loads the value `name` from its slot into `reg`."""
        var slot = self.slot(name)
        self.asm.ins("movq", String(slot, ", ", reg.q()))

    def store(mut self, name: String, reg: Reg) raises Unlowered:
        """Stores `reg` into the slot of the value `name`."""
        var slot = self.slot(name)
        self.asm.ins("movq", String(reg.q(), ", ", slot))

    def load_pair(mut self, lo: Reg, hi: Reg, name: String) raises Unlowered:
        """Loads the `i128` value `name` from its two slots: its low half
        into `lo` and its high half into `hi`."""
        var slot = self.slot(name)
        self.asm.ins("movq", String(slot, ", ", lo.q()))
        self.asm.ins("movq", String(slot.high(), ", ", hi.q()))

    def eightbytes(self, name: String) raises Unlowered -> List[Mem]:
        """The slots of each eightbyte of the value `name`, its low half
        first: one, or two for an `i128`."""
        var slot = self.slot(name)
        if self.width(name) == PAIR:
            return [slot, slot.high()]
        return [slot]

    def store_pair(mut self, name: String, lo: Reg, hi: Reg) raises Unlowered:
        """Stores `lo` and `hi` into the two slots of the `i128` value
        `name`, as its low half and its high half."""
        var slot = self.slot(name)
        self.asm.ins("movq", String(lo.q(), ", ", slot))
        self.asm.ins("movq", String(hi.q(), ", ", slot.high()))

    def neg_pair(mut self):
        """Negates the `i128` in `%rdx:%rax`."""
        self.asm.ins("negq", "%rax")
        self.asm.ins("adcq", "$0, %rdx")
        self.asm.ins("negq", "%rdx")

    def block_params(self, label: String) raises Unlowered -> List[Def]:
        """The arguments of the block labelled `label`."""
        var p = self.params.get(label)
        if not p:
            raise Unlowered.why(
                String("^", label, " is not a block of the function")
            )
        return p.value().copy()

    def block_label(self, label: String) -> String:
        """The assembly label of the block labelled `label`."""
        return block_label(self.func, label)

    def falls_through(self, label: String) -> Bool:
        """Whether the block labelled `label` comes right after the one
        being lowered, so that its code follows with no jump."""
        return Bool(self.next) and self.next.value() == label

    def local_label(mut self) -> String:
        """A new local label of the function, `.Lc` with the function's
        index and a count, which no block label can be."""
        self.locals += 1
        return String(".Lc", self.func, "_", self.locals)

    def define(mut self, defs: List[Def]) -> List[String]:
        """Records the width of each of `defs`, and returns why the backend
        does not lower each one it does not."""
        var out = List[String]()
        for d in defs:
            var l = lowered(d.ty)
            var w = l.width
            var why = l.why
            var t = core_type(d.ty)
            if t and t.value().kind == PTR_KIND:
                try:
                    _ = realised(self.layout, t.value().a)
                except e:
                    w = None
                    why = String(e)
            if not w:
                out.append(String("%", d.name, ": ", why))
            self.widths[d.name] = w
            self.classes[d.name] = l.class_
        return out^


def is_pair(cx: Cx, op: Op) raises Unlowered -> Bool:
    """Whether the first result of `op` is an `i128`, so that the op
    lowers through register pairs. An op with no result is lowered by its
    own rule, which reports its shape."""
    if len(op.results) == 0:
        return False
    return cx.width(op.results[0].name) == PAIR


def at(
    f: Func, block: Optional[Int], op: Optional[Int], var message: String
) -> Diagnostic:
    """A diagnostic about `f`: at its block at index `block`, or at the op
    `op` of it, located as the verifier locates its own."""
    if block and op:
        return Diagnostic.at_op(
            f.name, f.body.blocks[block.value()], op.value(), message^
        )
    if block:
        return Diagnostic.at_block(
            f.name, f.body.blocks[block.value()], message^
        )
    return Diagnostic(message^, Optional(f.name.copy()), None, None, None)


def block_label(i: Int, label: String) -> String:
    """The local label of block `label` of the `i`-th function."""
    return String(".Lb", i, "_", label)
