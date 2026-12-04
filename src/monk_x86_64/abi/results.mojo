"""Where a monk function's results go (ADR-2026-10-30-1232): as System V
returns a structure with one member per result, each aligned to 8 bytes,
or to 16 for an `i128`.

A result of at most 64 bits takes one eightbyte, an `i128` two, its low
half first. Results of one or two eightbytes come back in registers, as
System V classifies them: each INTEGER eightbyte in the next of `%rax`
and `%rdx`, and each SSE eightbyte, an `f32` or an `f64`, in the next of
`%xmm0` and `%xmm1`
(`docs/decisions/x86-64-backend-abi.md#floats-in-sse-registers`). More
go in a result area that the caller provides in its frame:
it passes the area's address as the call's first argument, and the
callee writes every result there and returns the address in `%rax`.
A narrow integer result marked `sext` or `zext` is extended at return
(ADR-2026-11-09-1547). An unmarked `i1` is 0 or 1 in its eightbyte. The caller stores
each eightbyte in a slot as it comes
(`docs/decisions/x86-64-backend-abi.md#calls-between-monk-functions`).

`ret`, `call` and the entry wrapper all lay out and move their results
here, so the convention has one definition.
"""

from monk_ir.ir.attr import Type
from monk_ir.ir.module import Func

from monk_x86_64.abi.regs import RESULT_REG
from monk_x86_64.asm import Asm, Mem, Reg
from monk_x86_64.width import Class, Ext, class_of, extend


def result_extensions(f: Func) -> List[Optional[Ext]]:
    """The extension of each result eightbyte through the last marked
    result. An i128 occupies two places before the next result."""
    var extensions = List[Optional[Ext]]()
    for i in range(min(len(f.results), len(f.result_attrs))):
        extensions.append(Ext.marker(f.result_attrs[i]))
        if class_of(f.results[i]) == Class.Pair:
            extensions.append(None)
    return extensions^


def result_regs() -> List[Reg]:
    """The registers that carry the first two eightbytes of results, in
    order."""
    return [RESULT_REG, Reg.Rdx]


__union Place(Copyable, Equatable, Movable, Writable):
    """Where one eightbyte of a list of results goes."""

    case reg(Reg)
    """In this register."""
    case xmm(UInt8)
    """In the SSE register `%xmmN`."""
    case area(Int32)
    """At this offset in the result area."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the place, as a test's message shows it."""
        match self:
            case .reg(r):
                writer.write("Reg(", r, ")")
            case .xmm(n):
                writer.write("Xmm(", n, ")")
            case .area(at):
                writer.write("Area(", at, ")")


@fieldwise_init
struct Area(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """What a caller's frame holds for its calls whose results go in
    memory."""

    var address: Mem
    """The slot that holds the area's address while a call passes it."""
    var base: Mem
    """The area's lowest byte, 16-byte aligned."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the two slots, as a test's message shows them."""
        writer.write("Area(", self.address, ", ", self.base, ")")


def fits(bytes: UInt64) raises -> Int32:
    """`bytes` as a displacement, or raises when it is beyond 2 GiB."""
    if bytes > UInt64(Int32.max):
        raise Error("the results take more than a result area of 2 GiB holds")
    return Int32(bytes)


def next_multiple(x: UInt64, m: UInt64) -> UInt64:
    """The least multiple of `m` that is at least `x`."""
    return (x + m - 1) // m * m


@fieldwise_init
struct Layout(Copyable, Equatable, Movable):
    """Where each result of a function or a call goes."""

    var places_: List[Place]
    """One place per eightbyte, in order: a result of at most 64 bits has
    one, an `i128` two, its low half first."""
    var area_: Int32
    """The bytes of the result area, a multiple of 16; 0 when every result
    comes back in registers."""

    @staticmethod
    def of_classes(classes: List[Class]) raises -> Layout:
        """The layout of results of the classes `classes`. Raises when the
        area would not fit in the 2 GiB that a displacement reaches."""
        var words = 0
        for c in classes:
            words += c.words()
        var regs = result_regs()
        if words <= len(regs):
            var int = 0
            var sse: UInt8 = 0
            var places = List[Place](capacity=words)
            for c in classes:
                for _ in range(c.words()):
                    if c == Class.Sse:
                        places.append(Place.xmm(sse))
                        sse += 1
                    else:
                        places.append(Place.reg(regs[int]))
                        int += 1
            return Layout(places^, 0)
        var places = List[Place](capacity=words)
        var end: UInt64 = 0
        for c in classes:
            var n = UInt64(c.words())
            var at = next_multiple(end, 8 * n)
            for k in range(n):
                places.append(Place.area(fits(at + 8 * k)))
            end = at + 8 * n
        var area = fits(next_multiple(end, 16))
        return Layout(places^, area)

    @staticmethod
    def of_types(types: List[Type]) raises -> Layout:
        """The layout of results of the types `types`. A type that the
        backend does not lower counts as one eightbyte: lowering reports it
        where its value is defined, so no code is built with this layout."""
        var classes = List[Class](capacity=len(types))
        for t in types:
            classes.append(class_of(t))
        return Layout.of_classes(classes)

    def places(self) -> List[Place]:
        """Where each eightbyte of the results goes, in order."""
        return self.places_.copy()

    def area(self) -> Int32:
        """The bytes of the result area that a caller provides, a multiple of
        16, or 0 when the results come back in registers."""
        return self.area_

    def in_memory(self) -> Bool:
        """Whether the results go in a result area."""
        return self.area_ > 0

    def hidden_arguments(self) -> Int:
        """The words that a call passes before its own arguments: the area's
        address when the results go in memory, and nothing otherwise."""
        return 1 if self.in_memory() else 0

    def give(
        self,
        mut asm: Asm,
        address: Optional[Mem],
        from_: List[Tuple[Mem, UInt32]],
        extensions: List[Optional[Ext]] = List[Optional[Ext]](),
    ) raises:
        """What `ret` does before the epilogue: puts each eightbyte of the
        results, read from its slot in `from_` with its value's width, where
        it goes. `extensions` gives the marked eightbytes of the signature.
        An unmarked `i1` goes as 0 or 1 in all 64 bits. `address` is the
        slot in which the function keeps the address of its result area,
        which it returns in `%rax`."""
        self.count(len(from_))
        var base = RESULT_REG
        if self.in_memory():
            if not address:
                raise Error("the function has no slot for its result area")
            asm.ins("movq", String(address.value(), ", ", base.q()))
        for i in range(len(self.places_)):
            var slot = from_[i][0]
            var w = from_[i][1]
            var reg = Reg.Rcx
            var at: Optional[Int32] = None
            match self.places_[i]:
                case .reg(r):
                    reg = r
                case .xmm(n):
                    asm.ins("movq", String(slot, ", %xmm", n))
                    continue
                case .area(a):
                    at = a
            asm.ins("movq", String(slot, ", ", reg.q()))
            if i < len(extensions) and extensions[i]:
                extend(asm, extensions[i].value(), w, reg)
            elif w == 1:
                extend(asm, Ext.Zero, 1, reg)
            if at:
                asm.ins(
                    "movq",
                    String(reg.q(), ", ", at.value(), "(", base.q(), ")"),
                )

    def pass_area(self, mut asm: Asm, area: Area):
        """What a caller does before the call when the results go in memory:
        it stores the address of its frame's result area in the slot that
        the call passes first
        (`docs/decisions/x86-64-backend-abi.md#one-emitter-for-monk-calls`)."""
        var rax = RESULT_REG.q()
        asm.ins("leaq", String(area.base, ", ", rax))
        asm.ins("movq", String(rax, ", ", area.address))

    def receive(
        self, mut asm: Asm, area: Optional[Area], into: List[Mem]
    ) raises:
        """What a caller does after the call: stores each eightbyte of the
        results, as it comes, in its slot in `into`. `area` is the caller's
        result area, which the call was given when the results go in
        memory."""
        self.count(len(into))
        var moves = List[Tuple[Bool, String, Mem]](capacity=len(into))
        for i in range(len(self.places_)):
            var from_: String
            var in_area = False
            match self.places_[i]:
                case .reg(r):
                    from_ = r.q()
                case .xmm(n):
                    from_ = String("%xmm", n)
                case .area(at):
                    if not area:
                        raise Error("the caller has no result area")
                    var disp = Int(area.value().base.disp) + Int(at)
                    if disp < Int(Int32.min) or disp > Int(Int32.max):
                        raise Error(
                            "the result area is out of the reach of %rbp"
                        )
                    from_ = String(Mem(Int32(disp)))
                    in_area = True
            moves.append((in_area, from_^, into[i]))
        var rax = RESULT_REG.q()
        for m in moves:
            if m[0]:
                asm.ins("movq", String(m[1], ", ", rax))
                asm.ins("movq", String(rax, ", ", m[2]))
            else:
                asm.ins("movq", String(m[1], ", ", m[2]))

    def count(self, n: Int) raises:
        """Raises unless `n` slots were given, one per eightbyte."""
        if n != len(self.places_):
            raise Error(
                String(
                    "the results take ",
                    len(self.places_),
                    " eightbytes, and ",
                    n,
                    " slots were given",
                )
            )
