"""Memory intrinsics in generated programs (#47, pmatos/funk#234).

`@memory.ops` sets a 32-byte stack buffer with `memset`, stores its
argument and a second value with distinct bytes into the first 16 bytes,
then moves an overlapping range up and another one down with `memmove`,
copies a range of the first half into the second with `memcpy`, and sets a
short range of the second half. It returns the buffer as four `i64`s.

Each length is a constant of a random width of the backend, and the moves
always overlap, so a `memmove` that copies in the wrong direction changes a
result. The generator replays the ops on a list of bytes to state the
results of one run, and a second run, built to stay defined, is compared
with native code.
"""

from monk_ir.dialects.core.types import int_type, ptr_type
from monk_ir.generate.draw import pick
from monk_ir.generate.memory import load, store
from monk_ir.generate.program import SAFE_FUEL, Expect, Run, argument
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Func, Module
from monk_ir.text.chars import print_symbol

comptime FUNCTION = "memory.ops"
comptime SIZE = 32
"""The bytes of the buffer."""


def length_widths() -> List[UInt32]:
    """The widths of a length: those of the backend that hold `SIZE`."""
    return [8, 16, 32, 64]


struct Buffer(Movable):
    """The ops of `@memory.ops` so far, and the bytes they leave when the
    argument is `x`."""

    var loc: LocRef
    var entry: Block
    var bytes: List[UInt8]
    var next: Int

    def __init__(out self, loc: LocRef):
        self.loc = loc
        self.entry = Block("entry")
        self.bytes = List[UInt8]()
        for _ in range(SIZE):
            self.bytes.append(0)
        self.next = 0

    def fresh(mut self, stem: String) -> String:
        self.next += 1
        return String(stem, self.next)

    def length(mut self, mut rng: Rng, n: Int) -> String:
        """A constant `n` at a random width of `length_widths()`."""
        var widths = length_widths()
        var w = widths[pick(rng, len(widths))]
        var name = self.fresh("n")
        self.entry.ops.append(
            Op("const", self.loc)
            .attr(Attr.int(Int128(n)))
            .result(name, int_type(w))
        )
        return name^

    def at(mut self, offset: Int) -> String:
        """The address of byte `offset` of the buffer."""
        if offset == 0:
            return "buf"
        var k = self.fresh("k")
        var p = self.fresh("p")
        self.entry.ops.append(
            Op("const", self.loc)
            .attr(Attr.int(Int128(offset)))
            .result(k, int_type(64))
        )
        self.entry.ops.append(
            Op("ptradd", self.loc)
            .operand("buf")
            .operand(k)
            .result(p, ptr_type(0))
        )
        return p^

    def set(mut self, mut rng: Rng, dst: Int, byte: UInt8, n: Int):
        var p = self.at(dst)
        var v = self.fresh("b")
        self.entry.ops.append(
            Op("const", self.loc)
            .attr(Attr.int(Int128(Int8(byte))))
            .result(v, int_type(8))
        )
        var len = self.length(rng, n)
        self.entry.ops.append(
            Op("memset", self.loc)
            .attr(Attr.word("nonatomic"))
            .operand(p)
            .operand(v)
            .operand(len)
        )
        for i in range(n):
            self.bytes[dst + i] = byte

    def copy(mut self, mut rng: Rng, name: String, dst: Int, src: Int, n: Int):
        var d = self.at(dst)
        var s = self.at(src)
        var len = self.length(rng, n)
        self.entry.ops.append(
            Op(name, self.loc)
            .attr(Attr.word("nonatomic"))
            .operand(d)
            .operand(s)
            .operand(len)
        )
        var before = self.bytes.copy()
        for i in range(n):
            self.bytes[dst + i] = before[src + i]

    def word(self, offset: Int) -> Int64:
        """The `i64` at byte `offset`, little-endian."""
        var v = UInt64(0)
        for i in range(8):
            v |= UInt64(self.bytes[offset + i]) << UInt64(8 * i)
        return Int64(v)

    def put(mut self, offset: Int, v: Int64):
        for i in range(8):
            self.bytes[offset + i] = UInt8((UInt64(v) >> UInt64(8 * i)) & 0xFF)


def add(mut rng: Rng, mut module: Module, mut runs: List[Run], loc: LocRef):
    """Add `@memory.ops` to `module`, with a run whose results the generator
    states and one built to stay defined."""
    var x = Int64(rng.next_u64())
    var b = Buffer(loc)
    b.entry.ops.append(
        Op("alloca", loc)
        .attr(Attr.word("stack"))
        .attr(Attr.word("i64"))
        .attr(Attr.int(Int128(SIZE // 8)))
        .result("buf", ptr_type(0))
    )
    b.set(rng, 0, UInt8(rng.below(256)), SIZE)

    # Distinct bytes in the second word, even when `x`'s are all equal.
    var start = rng.below(256)
    var mask = UInt64(0)
    for i in range(8):
        mask |= ((start + UInt64(37 * i)) & 0xFF) << UInt64(8 * i)
    b.entry.ops.append(
        Op("const", loc)
        .attr(Attr.int(Int128(Int64(mask))))
        .result("mask", int_type(64))
    )
    b.entry.ops.append(
        Op("xor", loc).operand("x").operand("mask").result("y", int_type(64))
    )
    b.entry.ops.append(store(loc, "x", "buf"))
    b.put(0, x)
    var high = b.at(8)
    b.entry.ops.append(store(loc, "y", high))
    b.put(8, x ^ Int64(mask))

    for up in range(2):
        var low = 4 + Int(rng.below(4))
        var step = 1 + Int(rng.below(3))
        var n = 16 - low - step - Int(rng.below(2))
        if up == 0:
            b.copy(rng, "memmove", low + step, low, n)
        else:
            b.copy(rng, "memmove", low, low + step, n)
    var m = 1 + Int(rng.below(8))
    var src = Int(rng.below(UInt64(17 - m)))
    var dst = 16 + Int(rng.below(UInt64(17 - m)))
    b.copy(rng, "memcpy", dst, src, m)
    var r = 1 + Int(rng.below(8))
    b.set(rng, 16 + Int(rng.below(UInt64(17 - r))), UInt8(rng.below(256)), r)

    var expected = List[String]()
    var ret = Op("ret", loc)
    for k in range(SIZE // 8):
        var name = String("w", k)
        var p = b.at(8 * k)
        b.entry.ops.append(load(loc, p, name, int_type(64)))
        ret = ret^.operand(name)
        expected.append(String(b.word(8 * k)))
    b.entry.ops.append(ret^)

    var f = Func(FUNCTION).param("x", int_type(64))
    for _ in range(SIZE // 8):
        f = f^.result(int_type(64))
    module = module^.func(f^.block(b.entry.copy()))
    var symbol = print_symbol(String(FUNCTION))
    runs.append(
        Run(
            symbol,
            [String(x)],
            SAFE_FUEL,
            Expect.values(expected^),
            False,
        )
    )
    var other = argument(rng, 64)
    while other == String(x):
        other = argument(rng, 64)
    runs.append(Run(symbol^, [other^], SAFE_FUEL, None, True))
