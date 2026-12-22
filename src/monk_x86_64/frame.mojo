"""A function's frame under spill-everything register allocation
(`docs/decisions/x86-64-backend.md#frames-and-slots`).

Every value a function defines, parameters first, then each block's
arguments and each op's results in order, has an 8-byte slot of its own
below `%rbp`: the first at `-8(%rbp)`, the next at `-16(%rbp)`. An
`i128` has two slots next to each other, its low half at the lower
address (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`). An
op loads its operands from their slots into scratch registers, computes,
and stores each result into its slot. No value stays in a register from
one op to the next.

Below the values' slots, a frame holds what the result convention needs
(ADR-2026-10-30-1232): a slot for the address of the function's own
result area when its results go in memory, a slot for the address that
it passes to a call whose results go in memory, and at its bottom the
area for those calls, as large as the largest that one of them needs.

A function with an `sret` result whose aggregate comes back in memory
keeps the address of that memory, which it receives first, in the slot of
its result area's address. Each `byval` parameter that arrives in
registers, or has size 0, has 16 bytes of its own, 16-byte aligned, where
its copy lives (`abi.receive`). A function with a call whose stack
arguments need more than 16-byte alignment has a slot for `%rsp` around it
(`abi.call_symbol`).

A frame of a page or more is probed a page at a time as the prologue
makes room for it, so the stack grows one page after another and never
jumps over a guard region into memory below it.
"""

from std.collections import Dict

from monk_ir.dialects.core.types import PTR_KIND, core_type
from monk_ir.ir.attr import Type
from monk_ir.ir.body import Def
from monk_ir.ir.module import Func

from monk_x86_64.abi.layout import ByValue
from monk_x86_64.abi.results import Area, Layout, result_extensions
from monk_x86_64.abi.returned import returned
from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.lower.callee import callee
from monk_x86_64.width import Ext, words

comptime PAGE: Int32 = 4096
"""The size of a page: the stack grows, and a frame is probed, a page at a
time."""


def too_big() -> Error:
    """Why a frame cannot be built: it would reach beyond 2 GiB."""
    return Error("the function defines more values than a frame of 2 GiB holds")


struct Frame(Copyable, Movable):
    """The slots of a function's values, what its results and calls need,
    and the frame's size."""

    var slots: Dict[String, Mem]
    """The slot of each value, by name."""
    var tags: Dict[String, Mem]
    """The provenance companion word of each pointer value, by name, only
    in a scripted test build that tracks provenance."""
    var results: Optional[Mem]
    """The slot of the address of the function's own result area."""
    var return_extensions: List[Optional[Ext]]
    """The signature's extension markers, by result eightbyte."""
    var area: Optional[Area]
    """The result area for the function's calls."""
    var byval: List[Optional[Mem]]
    """For each parameter, the 16 bytes of its `byval` copy when it
    arrives in registers."""
    var sret: Optional[ByValue]
    """How the aggregate of the function's `sret` result comes back."""
    var save: Optional[Mem]
    """The slot that keeps `%rsp` around an over-aligned call."""
    var size_: Int32
    """The frame's size in bytes below `%rbp`."""

    def __init__(
        out self,
        f: Func,
        provenance: Bool = False,
        var shape: Shape = Shape(),
    ) raises:
        """The frame of `f`, or raises why it cannot have one: its slots must
        lie within 2 GiB of `%rbp`, the reach of a 32-bit displacement.
        `shape` gives what its aggregates that pass by value need."""
        var defs = List[Def]()
        for p in f.params:
            defs.append(p.copy())
        for b in f.body.blocks:
            for p in b.params:
                defs.append(p.copy())
            for o in b.ops:
                for r in o.results:
                    defs.append(r.copy())
        self.slots = Dict[String, Mem]()
        var used = 0
        for d in defs:
            used += words(d.ty)
            var disp = displacement(used)
            if not disp:
                raise too_big()
            if d.name not in self.slots:
                self.slots[d.name] = Mem(disp.value())
        self.tags = Dict[String, Mem]()
        if provenance:
            for d in defs:
                var t = core_type(d.ty)
                if t and t.value().kind == PTR_KIND and d.name not in self.tags:
                    used += 1
                    var disp = displacement(used)
                    if not disp:
                        raise too_big()
                    self.tags[d.name] = Mem(disp.value())
        var count = used
        var returns = Layout.of_types(f.results)
        self.return_extensions = result_extensions(f)
        self.results = None
        self.sret = shape.sret.copy()
        if returns.in_memory() or shape.hidden():
            count += 1
            var disp = displacement(count)
            if not disp:
                raise too_big()
            self.results = Mem(disp.value())
        var most: Int32 = 0
        for b in f.body.blocks:
            for op in b.ops:
                if op.name == "call_indirect" or callee(op):
                    var types = List[Type]()
                    for r in op.results:
                        types.append(r.ty.copy())
                    most = max(most, Layout.of_types(types).area())
        var address: Optional[Mem] = None
        if most > 0:
            count += 1
            var disp = displacement(count)
            if not disp:
                raise too_big()
            address = Mem(disp.value())
        self.save = None
        if shape.realign:
            count += 1
            var disp = displacement(count)
            if not disp:
                raise too_big()
            self.save = Mem(disp.value())
        self.byval = List[Optional[Mem]]()
        for needs in shape.areas:
            if not needs:
                self.byval.append(None)
                continue
            # Two slots, the lower at an even count: 16-byte aligned.
            count += 2 + count % 2
            var disp = displacement(count)
            if not disp:
                raise too_big()
            self.byval.append(Mem(disp.value()))
        var base = size_for(count)
        if not base or Int(base.value()) + Int(most) > Int(Int32.max):
            raise too_big()
        self.size_ = base.value() + most
        self.area = None
        if address:
            self.area = Area(address.value(), Mem(-self.size_))

    def slot(self, name: String) -> Optional[Mem]:
        """The slot of the value named `name`: for an `i128`, the slot of
        its low half, whose `Mem.high` is the slot of its high half."""
        return self.slots.get(name)

    def results_address(self) -> Optional[Mem]:
        """The slot that holds the address of the function's own result
        area, which it receives first, when its results go in memory."""
        return self.results

    def result_area(self) -> Optional[Area]:
        """The result area for the function's calls whose results go in
        memory, if it makes any."""
        return self.area

    def size(self) -> Int32:
        """The frame's size in bytes below `%rbp`: a multiple of 16."""
        return self.size_


@fieldwise_init
struct Shape(Copyable, Movable):
    """What a function's frame holds for its aggregates that pass by
    value (`lower.byvalue.frame_shape`)."""

    var areas: List[Bool]
    """For each parameter, whether it is a `byval` copy that needs 16
    bytes of the frame."""
    var sret: Optional[ByValue]
    """How the aggregate of an `sret` result comes back."""
    var realign: Bool
    """Whether a call needs its stack arguments aligned past 16 bytes."""

    def __init__(out self):
        """No aggregate."""
        self.areas = List[Bool]()
        self.sret = None
        self.realign = False

    def hidden(self) -> Bool:
        """Whether the function receives the address of its `sret` memory
        first."""
        return Bool(self.sret) and not returned(self.sret.value().classes)


def displacement(n: Int) -> Optional[Int32]:
    """The displacement of the `n`-th slot, from 1: `-8 * n`. A value that
    ends with the `n`-th slot starts there: an `i128` that takes the slots
    `n - 1` and `n` has its low half at `-8 * n`."""
    if n > Int(Int32.max) or -8 * n < Int(Int32.min):
        return None
    return Int32(-8 * n)


def size_for(n: Int) -> Optional[Int32]:
    """The size of a frame of `n` slots: `8 * n`, rounded up to 16 so that
    `%rsp` stays 16-byte aligned, as calls need."""
    if n > Int(Int32.max) or 8 * n + 15 > Int(Int32.max):
        return None
    return Int32((8 * n + 15) & ~15)


def prologue(mut asm: Asm, size: Int32):
    """The standard prologue: saves `%rbp`, points it at the frame, and
    makes room for `size` bytes of slots.

    A frame of a page or more is probed: the prologue moves `%rsp` down a
    page at a time and touches each page as it goes, then makes room for
    the rest, which is less than a page. A smaller frame is one `subq`, at
    most 4080 bytes. Either way the next write, a call's return address or
    a stack argument after its padding, is at most a page below the last
    access, so the stack grows in order, and a frame too large for its
    stack faults on the guard page below it rather than writing past it
    (`docs/decisions/x86-64-backend.md#stack-probes`). The probe loop
    counts in `%r11`, which carries no argument, so the parameters are
    still in their registers after it."""
    asm.ins("pushq", "%rbp")
    asm.ins("movq", "%rsp, %rbp")
    var pages: Int32 = 0
    var rest = size
    if size >= PAGE:
        pages = size // PAGE
        rest = size % PAGE
    if pages > 0:
        var count = Reg.R11.at(32)
        asm.ins("movl", String("$", pages, ", ", count))
        asm.label("1")
        asm.ins("subq", String("$", PAGE, ", %rsp"))
        asm.ins("orq", "$0, (%rsp)")
        asm.ins("decl", count)
        asm.ins("jnz", "1b")
    if rest > 0:
        asm.ins("subq", String("$", rest, ", %rsp"))


def epilogue(mut asm: Asm):
    """The epilogue: drops the frame, restores `%rbp` and returns."""
    asm.ins0("leave")
    asm.ins0("ret")
