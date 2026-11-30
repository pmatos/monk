"""The unsigned integers of any size that reading and spelling a float
constant compute with: products by powers of two and ten, comparisons,
differences and quotients that fit a `UInt128` or a few hundred bits. The
port of funk's `dialects/core/float_text/big.rs`.
"""

from std.bit import count_leading_zeros


def pow10_u32(k: Int) -> UInt32:
    """`10^k`, for `k <= 9`."""
    var p = UInt32(1)
    for _ in range(k):
        p *= 10
    return p


struct Big(Comparable, Copyable, Equatable, Movable, Writable):
    """An unsigned integer, as little-endian 32-bit limbs with no high zero
    limb."""

    var limbs: List[UInt32]
    """The limbs, least significant first."""

    def __init__(out self, var limbs: List[UInt32]):
        """The integer of these limbs, which have no high zero limb."""
        self.limbs = limbs^

    @staticmethod
    def zero() -> Big:
        """Zero, with no limbs."""
        return Big(List[UInt32]())

    @staticmethod
    def from_u128(var v: UInt128) -> Big:
        """The value `v`."""
        var limbs = List[UInt32]()
        while v != 0:
            limbs.append(UInt32(v & 0xFFFFFFFF))
            v >>= 32
        return Big(limbs^)

    @staticmethod
    def from_digits(ds: StringSpan) -> Big:
        """The value of the decimal digits `ds`."""
        var n = Big.zero()
        var b = ds.as_bytes()
        for start in range(0, len(b), 9):
            var end = min(start + 9, len(b))
            var value = UInt32(0)
            for i in range(start, end):
                value = value * 10 + UInt32(b[i] - 48)
            n.mul_add_small(pow10_u32(end - start), value)
        return n^

    def is_zero(self) -> Bool:
        """Whether the value is zero."""
        return len(self.limbs) == 0

    def to_u128(self) -> Optional[UInt128]:
        """The value, when it fits a `UInt128`."""
        if len(self.limbs) > 4:
            return None
        var a = UInt128(0)
        for i in reversed(range(len(self.limbs))):
            a = (a << 32) | UInt128(self.limbs[i])
        return a

    def bit_len(self) -> UInt64:
        """The number of bits needed to write the value; 0 for zero."""
        var n = len(self.limbs)
        if n == 0:
            return 0
        var top = self.limbs[n - 1]
        return 32 * (UInt64(n) - 1) + UInt64(32 - count_leading_zeros(top))

    def trim(var self) -> Big:
        """The value with its high zero limbs dropped."""
        while len(self.limbs) > 0 and self.limbs[len(self.limbs) - 1] == 0:
            _ = self.limbs.pop()
        return self^

    def mul_add_small(mut self, m: UInt32, a: UInt32):
        """`self · m + a`, in place."""
        var carry = UInt64(a)
        for i in range(len(self.limbs)):
            var v = UInt64(self.limbs[i]) * UInt64(m) + carry
            self.limbs[i] = UInt32(v & 0xFFFFFFFF)
            carry = v >> 32
        if carry != 0:
            self.limbs.append(UInt32(carry))

    def mul_pow10(self, var k: UInt64) -> Big:
        """`self · 10^k`."""
        var n = self.copy()
        while k >= 9:
            n.mul_add_small(1_000_000_000, 0)
            k -= 9
        n.mul_add_small(pow10_u32(Int(k)), 0)
        return n^.trim()

    def shl(self, k: UInt64) -> Big:
        """`self · 2^k`."""
        if self.is_zero():
            return Big.zero()
        var limbs = Int(k // 32)
        var bits = UInt32(k % 32)
        var out = List[UInt32](length=limbs, fill=0)
        var carry = UInt32(0)
        for l in self.limbs:
            out.append(l if bits == 0 else (l << bits) | carry)
            carry = 0 if bits == 0 else l >> (32 - bits)
        out.append(carry)
        return Big(out^).trim()

    def sub(self, other: Big) -> Big:
        """`self - other`, for `other <= self`."""
        var out = self.limbs.copy()
        var borrow = Int64(0)
        for i in range(len(out)):
            var o = Int64(other.limbs[i]) if i < len(other.limbs) else Int64(0)
            var v = Int64(out[i]) - o - borrow
            borrow = 1 if v < 0 else 0
            out[i] = UInt32(v + (borrow << 32))
        return Big(out^).trim()

    def add(self, other: Big) -> Big:
        """`self + other`."""
        var n = max(len(self.limbs), len(other.limbs))
        var out = List[UInt32](capacity=n + 1)
        var carry = UInt64(0)
        for i in range(n):
            var a = UInt64(self.limbs[i]) if i < len(self.limbs) else UInt64(0)
            var b = UInt64(other.limbs[i]) if i < len(other.limbs) else UInt64(
                0
            )
            var v = a + b + carry
            out.append(UInt32(v & 0xFFFFFFFF))
            carry = v >> 32
        out.append(UInt32(carry))
        return Big(out^).trim()

    def mul(self, other: Big) -> Big:
        """`self · other`, limb by limb."""
        var out = List[UInt32](
            length=len(self.limbs) + len(other.limbs) + 1, fill=0
        )
        for i in range(len(self.limbs)):
            var a = UInt64(self.limbs[i])
            var carry = UInt64(0)
            for j in range(len(other.limbs)):
                var v = UInt64(out[i + j]) + a * UInt64(other.limbs[j]) + carry
                out[i + j] = UInt32(v & 0xFFFFFFFF)
                carry = v >> 32
            var k = i + len(other.limbs)
            while carry != 0:
                var v = UInt64(out[k]) + carry
                out[k] = UInt32(v & 0xFFFFFFFF)
                carry = v >> 32
                k += 1
        return Big(out^).trim()

    def div_rem(self, d: Big) -> Tuple[Big, Big]:
        """`(self / d, self % d)` by long division, one quotient bit at a
        time: the quotients that reading and spelling take are short."""
        if self.cmp(d) < 0:
            return (Big.zero(), self.copy())
        var shift = self.bit_len() - d.bit_len()
        var ds = d.shl(shift)
        var q = List[UInt32](length=Int(shift // 32 + 1), fill=0)
        var r = self.copy()
        for k in range(Int(shift), -1, -1):
            var i = UInt64(k)
            if r.cmp(ds) >= 0:
                r = r.sub(ds)
                q[Int(i // 32)] |= UInt32(1) << UInt32(i % 32)
            ds.shr1()
        return (Big(q^).trim(), r^)

    def shr1(mut self):
        """`self / 2`, in place."""
        var carry = UInt32(0)
        for i in reversed(range(len(self.limbs))):
            var low = self.limbs[i] & 1
            self.limbs[i] = (self.limbs[i] >> 1) | (carry << 31)
            carry = low
        if len(self.limbs) > 0 and self.limbs[len(self.limbs) - 1] == 0:
            _ = self.limbs.pop()

    def is_even(self) -> Bool:
        """Whether the value is even."""
        return len(self.limbs) == 0 or self.limbs[0] % 2 == 0

    def to_digits(self) -> String:
        """The decimal digits of the value, with no leading zeros."""
        var n = self.copy()
        var chunks = List[UInt64]()
        while not n.is_zero():
            var rem = UInt64(0)
            for i in reversed(range(len(n.limbs))):
                var v = (rem << 32) | UInt64(n.limbs[i])
                n.limbs[i] = UInt32(v // 1_000_000_000)
                rem = v % 1_000_000_000
            n = n^.trim()
            chunks.append(rem)
        if len(chunks) == 0:
            return "0"
        var out = String(chunks[len(chunks) - 1])
        for i in reversed(range(len(chunks) - 1)):
            var c = String(chunks[i])
            out += String("0") * (9 - c.byte_length())
            out += c
        return out^

    def cmp(self, other: Big) -> Int:
        """-1, 0 or 1 as `self` is below, equal to or above `other`: by
        the number of limbs, then limb by limb from the most significant."""
        if len(self.limbs) != len(other.limbs):
            return -1 if len(self.limbs) < len(other.limbs) else 1
        for i in reversed(range(len(self.limbs))):
            if self.limbs[i] != other.limbs[i]:
                return -1 if self.limbs[i] < other.limbs[i] else 1
        return 0

    def __eq__(self, other: Big) -> Bool:
        """Whether the two values are equal."""
        return self.cmp(other) == 0

    def __lt__(self, other: Big) -> Bool:
        """Whether `self` is below `other`."""
        return self.cmp(other) < 0

    def write_to(self, mut writer: Some[Writer]):
        """Writes the limbs, as `Big([l0, l1])`."""
        writer.write("Big([")
        for i in range(len(self.limbs)):
            if i > 0:
                writer.write(", ")
            writer.write(self.limbs[i])
        writer.write("])")
