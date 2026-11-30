"""Integer attributes, which have no limit of their own: the port of funk's
`ir/int.rs`.

An integer attribute is a value of its dialect: the dialect that reads it
bounds it, as a core constant must fit its type (`lean/Koan/Text/Lexical.lean`,
"Numbers"). A width goes up to 16,777,215 bits, so `Integer` holds the
canonical decimal spelling. Whether a value fits a width is decided from its
digit count or, near the width's limit, by comparing it with a power of two
written in decimal, in time n log n (pmatos/funk#37). `Nat` is a small
unsigned big integer for building values.

funk calls the integer `Int`. Mojo's builtin integer has that name, so
monk calls it `Integer`.
"""

from std.bit import count_leading_zeros

from monk_ir.ir.decimal import cmp_pow2

comptime LOG2_10_LOW: UInt128 = 108_852
"""A lower bound on log2(10) = 3.32192809..., as a multiple of 2^-15."""
comptime LOG2_10_HIGH: UInt128 = 108_853
"""An upper bound on log2(10), as a multiple of 2^-15."""

comptime MINUS = Byte(45)
comptime DIGIT_0 = Byte(48)
comptime DIGIT_1 = Byte(49)
comptime DIGIT_9 = Byte(57)


@fieldwise_init
struct Integer(Copyable, Equatable, Movable, Writable):
    """An integer, held as its one spelling: no leading zeros, no `+`, no
    `-0`."""

    var text: String
    """The canonical spelling."""

    @staticmethod
    def parse(s: StringSpan) -> Optional[Integer]:
        """The integer spelled `s`, if `s` is a canonical spelling."""
        var b = s.as_bytes()
        var start = 1 if len(b) > 0 and b[0] == MINUS else 0
        var n = len(b) - start
        if n == 0:
            return None
        if b[start] == DIGIT_0:
            if n == 1 and start == 0:
                return Integer(String(s))
            return None
        if b[start] < DIGIT_1 or b[start] > DIGIT_9:
            return None
        for i in range(start + 1, len(b)):
            if b[i] < DIGIT_0 or b[i] > DIGIT_9:
                return None
        return Integer(String(s))

    @staticmethod
    def from_nat(negative: Bool, magnitude: Nat) -> Integer:
        """The integer with this sign and magnitude. Zero is never
        negative."""
        var digits = magnitude.to_decimal()
        if negative and digits != "0":
            return Integer(String("-", digits))
        return Integer(digits^)

    @staticmethod
    def from_i128(v: Int128) -> Integer:
        """The integer `v`."""
        return Integer(String(v))

    def is_negative(self) -> Bool:
        """Whether the integer is below zero."""
        return self.text.startswith("-")

    def magnitude_digits(self) -> String:
        """The decimal digits of the absolute value."""
        if self.is_negative():
            return String(self.text[byte=1:])
        return self.text

    def fits_signed(self, width: UInt32) -> Bool:
        """Whether the integer is a two's-complement value of `width` bits:
        `-2^(w-1) <= v < 2^(w-1)`. At width 0, only `0` fits."""
        var digits = self.magnitude_digits()
        if width == 0:
            return digits == "0"
        var room = UInt64(width) - 1
        var by_length = below_pow2_by_length(digits.byte_length(), room)
        if by_length:
            return by_length.value()
        var order = cmp_pow2(digits, room)
        if order < 0:
            return True
        if order == 0:
            return self.is_negative()
        return False

    def write_to(self, mut writer: Some[Writer]):
        """Writes the canonical spelling."""
        writer.write(self.text)


def below_pow2_by_length(length: Int, room: UInt64) -> Optional[Bool]:
    """Whether every magnitude of `length` digits is below `2^room`, or none
    is, when the digit count alone decides it."""
    var n = UInt128(length)
    # The magnitude v has n digits: 10^(n-1) <= v < 10^n. With
    # LOG2_10_LOW < log2(10) < LOG2_10_HIGH, both over 2^15, these bounds
    # decide every length except about 48 near the width's limit, without
    # reading the digits.
    if (n - 1) * LOG2_10_LOW > UInt128(room) << 15:
        # v >= 10^(n-1) > 2^room.
        return False
    if n * LOG2_10_HIGH <= UInt128(room) << 15:
        # v < 10^n < 2^room.
        return True
    return None


comptime CHUNK: UInt32 = 1_000_000_000
"""The largest power of ten in a limb."""


@fieldwise_init
struct Nat(Copyable, Equatable, Movable):
    """An unsigned integer of any size, as little-endian 32-bit limbs with no
    high zero limb."""

    var limbs: List[UInt32]
    """The limbs, lowest first."""

    @staticmethod
    def from_decimal(digits: StringSpan) -> Nat:
        """The value of a string of decimal digits, in time quadratic in
        their number."""
        var n = Nat(List[UInt32]())
        var bytes = digits.as_bytes()
        var value: UInt32 = 0
        var scale: UInt32 = 1
        # Chunks of nine digits, the first holding what is left over, so
        # that a chunk ends where a multiple of nine digits follows. One loop
        # reads them: the nightly crashes on a loop over each chunk (#21).
        for i in range(len(bytes)):
            value = value * 10 + UInt32(bytes[i] - DIGIT_0)
            scale *= 10
            if (len(bytes) - 1 - i) % 9 == 0:
                n.mul_add(scale, value)
                value = 0
                scale = 1
        return n^

    @staticmethod
    def from_u128(var v: UInt128) -> Nat:
        """The value of a `UInt128`."""
        var limbs = List[UInt32]()
        while v != 0:
            limbs.append(UInt32(v & 0xFFFFFFFF))
            v >>= 32
        return Nat(limbs^)

    @staticmethod
    def ones(k: UInt64) -> Nat:
        """`2^k - 1`: `k` one bits."""
        var limbs = List[UInt32](length=Int(k // 32), fill=UInt32.max)
        if k % 32 != 0:
            limbs.append((UInt32(1) << UInt32(k % 32)) - 1)
        return Nat(limbs^)

    @staticmethod
    def pow2(k: UInt64) -> Nat:
        """`2^k`."""
        var limbs = List[UInt32](length=Int(k // 32), fill=0)
        limbs.append(UInt32(1) << UInt32(k % 32))
        return Nat(limbs^)

    def bit_len(self) -> UInt64:
        """The number of bits needed to write the value; 0 for zero."""
        if len(self.limbs) == 0:
            return 0
        var top = self.limbs[len(self.limbs) - 1]
        return 32 * UInt64(len(self.limbs) - 1) + UInt64(
            32 - Int(count_leading_zeros(top))
        )

    def is_power_of_two(self) -> Bool:
        """Whether the value is a power of two."""
        var n = len(self.limbs)
        if n == 0:
            return False
        var top = self.limbs[n - 1]
        if top & (top - 1) != 0:
            return False
        for i in range(n - 1):
            if self.limbs[i] != 0:
                return False
        return True

    def to_decimal(self) -> String:
        """The decimal digits of the value, with no leading zeros."""
        var n = self.copy()
        var chunks = List[UInt32]()
        while len(n.limbs) > 0:
            chunks.append(n.div_rem_small(CHUNK))
        if len(chunks) == 0:
            return "0"
        var out = String(chunks[len(chunks) - 1])
        for i in range(len(chunks) - 2, -1, -1):
            var s = String(chunks[i])
            for _ in range(9 - s.byte_length()):
                out += "0"
            out += s
        return out^

    def mul_add(mut self, m: UInt32, a: UInt32):
        """Sets the value to `value * m + a`."""
        var c = UInt64(a)
        for i in range(len(self.limbs)):
            var v = UInt64(self.limbs[i]) * UInt64(m) + c
            self.limbs[i] = UInt32(v & 0xFFFFFFFF)
            c = v >> 32
        if c != 0:
            self.limbs.append(UInt32(c))

    def div_rem_small(mut self, d: UInt32) -> UInt32:
        """Divides the value by `d` and returns the remainder."""
        var rem: UInt64 = 0
        for i in range(len(self.limbs) - 1, -1, -1):
            var v = (rem << 32) | UInt64(self.limbs[i])
            self.limbs[i] = UInt32(v // UInt64(d))
            rem = v % UInt64(d)
        while len(self.limbs) > 0 and self.limbs[len(self.limbs) - 1] == 0:
            _ = self.limbs.pop()
        return UInt32(rem)
