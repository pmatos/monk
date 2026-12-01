"""The text of a float constant (`lean/Koan/Core/FloatText.lean`,
ADR-2026-11-11-1438): the port of funk's `dialects/core/float_text/mod.rs`.

A value of `float<e,m>` has one spelling. A finite value of a format with
decimals, `2 <= e <= 15` and `1 <= m <= 112`, is the shortest decimal that
reads back to its bits; of two such, the nearer to the value, and of two
equally near, the one whose last digit is even. Its digits are laid out
plainly when its decimal exponent `E` lies in `-4 <= E < 16`, as `1.5` or
`0.0001`, and otherwise as `1.5e-7`. Every other value, and every value of
a wider format, is `0x` and its bits in `ceil((1 + e + m) / 4)` lowercase
hexadecimal digits.

Reading a decimal rounds its exact value to nearest even at the format. A
literal decodes only when it is the spelling of the bits it reads as. Before
reading a decimal, the reader rejects one whose whole part or fraction has
more than 64 digits, or whose exponent is more than 9999 in magnitude: no
spelling has them.
"""


from monk_ir.dialects.core.float_text_big import Big
from monk_ir.ir.names import is_float_lit
from monk_sys.panic import panic

comptime MAX_DIGITS: Int = 64
"""The bounds that the reader checks before reading a decimal: the most
digits of a whole part or a fraction."""
comptime MAX_EXP: UInt64 = 9999
"""The bounds that the reader checks before reading a decimal: the largest
magnitude of an exponent."""


def has_decimals(e: UInt32, m: UInt32) -> Bool:
    """Whether the finite values of `float<e,m>` are spelled in decimal."""
    return e >= 2 and e <= 15 and m >= 1 and m <= 112


def unsigned_abs(k: Int) -> UInt64:
    """The magnitude of `k`, as Rust's `i64::unsigned_abs` gives it: exact
    for the most negative `Int` too."""
    if k >= 0:
        return UInt64(k)
    return UInt64(-(k + 1)) + 1


def pow2(k: UInt32) -> UInt128:
    """`2^k`, for `k < 128`."""
    return UInt128(1) << UInt128(k)


@fieldwise_init
struct Format(Copyable, ImplicitlyCopyable, Movable):
    """A format with decimals: its fields and the bounds of its exponents."""

    var e: UInt32
    """The exponent bits."""
    var m: UInt32
    """The explicit mantissa bits."""

    def bias(self) -> Int:
        """The exponent bias, `2^(e-1) - 1`."""
        return (1 << Int(self.e - 1)) - 1

    def sign(self) -> UInt128:
        """The sign bit."""
        return pow2(self.e + self.m)

    def min_quantum(self) -> Int:
        """The exponent of the quantum of subnormals, the smallest of all."""
        return 1 - self.bias() - Int(self.m)

    def read(self, neg: Bool, d: Big, k: Int) -> UInt128:
        """The bits of `-1^neg · d · 10^k`, rounded to nearest even."""
        return self.read_scaled(
            neg, d, k, Big.from_u128(1).mul_pow10(unsigned_abs(k))
        )

    def read_scaled(self, neg: Bool, d: Big, k: Int, p: Big) -> UInt128:
        """`read`, given `p = 10^|k|`."""
        var sign = self.sign() if neg else UInt128(0)
        if d.is_zero():
            return sign
        var num: Big
        var den: Big
        if k >= 0:
            num = d.mul(p)
            den = Big.from_u128(1)
        else:
            num = d.copy()
            den = p.copy()
        # `t = floor(log2 x)`, from the lengths of the two, then exactly.
        var t = Int(num.bit_len()) - Int(den.bit_len())
        var at_t = scaled(num, den, t)
        if at_t[0] < at_t[1]:
            t -= 1
        var q = max(t - Int(self.m), self.min_quantum())
        var at_q = scaled(num, den, q)
        var qr = at_q[0].div_rem(at_q[1])
        var whole = qr[0].to_u128()
        if not whole:
            panic("a quotient below 2^(m + 2)")
        var mant = whole.value()
        var order = qr[1].shl(1).cmp(at_q[1])
        if order > 0:
            mant += 1
        elif order == 0:
            mant += mant & 1
        if mant == pow2(self.m + 1):
            mant >>= 1
            q += 1
        if mant < pow2(self.m):
            return sign | mant
        var biased = q + Int(self.m) + self.bias()
        var top = (1 << Int(self.e)) - 1
        if biased >= top:
            return sign | (UInt128(top) << UInt128(self.m))
        return (
            sign | (UInt128(biased) << UInt128(self.m)) | (mant - pow2(self.m))
        )

    def decimal(self, b: UInt128) -> Optional[String]:
        """The decimal that spells the bits `b`, when they are a zero or
        finite and the search finds one."""
        var neg = b & self.sign() != 0
        var all_ones = pow2(self.e) - 1
        var field = (b >> UInt128(self.m)) & all_ones
        var man = b & (pow2(self.m) - 1)
        var mant: UInt128
        var x: Int
        if field == 0:
            if man == 0:
                return String("-0.0") if neg else String("0.0")
            mant = man
            x = self.min_quantum()
        elif field == all_ones:
            return None
        else:
            mant = man | pow2(self.m)
            x = Int(field) - self.bias() - Int(self.m)
        var num = Big.from_u128(mant).shl(UInt64(max(x, 0)))
        var den = Big.from_u128(1).shl(UInt64(max(-x, 0)))
        var top = dec_exponent(num, den)
        for n in range(1, Int(self.m) + 5):
            var j = top - n + 1
            var p = Big.from_u128(1).mul_pow10(unsigned_abs(j))
            var a: Big
            var d: Big
            if j >= 0:
                a = num.copy()
                d = den.mul(p)
            else:
                a = num.mul(p)
                d = den.copy()
            var qr = a.div_rem(d)
            var lo = qr[0].copy()
            var hi = lo.add(Big.from_u128(1))
            var lo_ok = self.read_scaled(neg, lo, j, p) == b
            var hi_ok = (
                not qr[1].is_zero() and self.read_scaled(neg, hi, j, p) == b
            )
            if lo_ok and hi_ok:
                var below = qr[1].copy()
                var above = hi.mul(d).sub(a)
                if below < above or (below == above and lo.is_even()):
                    return layout(neg, lo, j)
                return layout(neg, hi, j)
            if lo_ok:
                return layout(neg, lo, j)
            if hi_ok:
                return layout(neg, hi, j)
        return None


def scaled(num: Big, den: Big, q: Int) -> Tuple[Big, Big]:
    """`(a, b)` with `a / b = (num / den) / 2^q`."""
    if q >= 0:
        return (num.copy(), den.shl(UInt64(q)))
    return (num.shl(unsigned_abs(q)), den.copy())


def by_pow10(num: Big, den: Big, j: Int) -> Tuple[Big, Big]:
    """`(a, b)` with `a / b = (num / den) / 10^j`."""
    if j >= 0:
        return (num.copy(), den.mul_pow10(UInt64(j)))
    return (num.mul_pow10(unsigned_abs(j)), den.copy())


def dec_exponent(num: Big, den: Big) -> Int:
    """`E` with `10^E <= num / den < 10^(E+1)`, for a positive rational."""

    def at_least(t: Int) {imm num, imm den} -> Bool:
        var ab = by_pow10(num, den, t)
        return ab[0] >= ab[1]

    var t = ((Int(num.bit_len()) - Int(den.bit_len())) * 30103) // 100_000
    while not at_least(t):
        t -= 1
    while at_least(t + 1):
        t += 1
    return t


def zeros(n: Int) -> String:
    """`n` zeros."""
    return String("0") * n


def layout(neg: Bool, c: Big, var j: Int) -> String:
    """The text of `-1^neg · c · 10^j`, with `c > 0`."""
    var all = c.to_digits()
    var length = all.byte_length()
    while length > 1 and all.as_bytes()[length - 1] == 48:
        length -= 1
        j += 1
    var ds = String(all[byte=:length])
    var e = j + length - 1
    var sign = "-" if neg else ""
    if not (-4 <= e and e < 16):
        var rest = String("0") if length == 1 else String(ds[byte=1:])
        return String(sign, ds[byte=:1], ".", rest, "e", e)
    if j >= 0:
        return String(sign, ds, zeros(j), ".0")
    var point = length + j
    if point > 0:
        return String(sign, ds[byte=:point], ".", ds[byte=point:])
    return String(sign, "0.", zeros(-point), ds)


def hex_digits(e: UInt32, m: UInt32) -> UInt64:
    """The number of hexadecimal digits of the bits of `float<e,m>`:
    `ceil((1 + e + m) / 4)`."""
    return (1 + UInt64(e) + UInt64(m) + 3) // 4


def hex_text(e: UInt32, m: UInt32, b: UInt128) -> String:
    """`0x` and the bits `b` of `float<e,m>` in hexadecimal."""
    comptime HEX = "0123456789abcdef"
    var nibbles = List[Int]()
    var v = b
    while True:
        nibbles.append(Int(v & 15))
        v >>= 4
        if v == 0:
            break
    var out = String("0x")
    var w = Int(hex_digits(e, m))
    if len(nibbles) < w:
        out += zeros(w - len(nibbles))
    for i in reversed(range(len(nibbles))):
        var d = nibbles[i]
        out += HEX[byte = d : d + 1]
    return out^


def spell_float(e: UInt32, m: UInt32, b: UInt128) -> String:
    """The one spelling of the bits `b` of `float<e,m>`, a format of at
    most 128 bits."""
    if has_decimals(e, m):
        var f = Format(e, m)
        var s = f.decimal(b)
        if s:
            var back = read_decimal(f, s.value())
            if back and back.value() == b:
                return s.value()
    return hex_text(e, m, b)


def parse_i64(s: StringSpan) -> Optional[Int]:
    """The integer `s` spells, as Rust's `str::parse::<i64>` reads it: a
    `+` or `-`, if any, and one or more decimal digits, of a value that
    fits 64 bits."""
    var b = s.as_bytes()
    var start = 1 if len(b) > 0 and (b[0] == 43 or b[0] == 45) else 0
    var negative = len(b) > 0 and b[0] == 45
    if len(b) == start:
        return None
    var limit = UInt64(1) << 63 if negative else (UInt64(1) << 63) - 1
    var v = UInt64(0)
    for i in range(start, len(b)):
        var c = b[i]
        if c < 48 or c > 57:
            return None
        var digit = UInt64(c - 48)
        if v > (limit - digit) // 10:
            return None
        v = v * 10 + digit
    if negative:
        if v == UInt64(1) << 63:
            return Int.min
        return -Int(v)
    return Int(v)


def read_decimal(f: Format, s: StringSpan) -> Optional[UInt128]:
    """The bits that the decimal `s` reads as, within the reader's bounds."""
    var body = s[byte=1:] if s.startswith("-") else s[byte=0:]
    var mantissa = body
    var exp = 0
    var at_e = body.find("e")
    if at_e:
        mantissa = body[byte = : at_e.value()]
        var parsed = parse_i64(body[byte = at_e.value() + 1 :])
        if not parsed:
            return None
        exp = parsed.value()
    var at_dot = mantissa.find(".")
    if not at_dot:
        return None
    var whole = mantissa[byte = : at_dot.value()]
    var frac = mantissa[byte = at_dot.value() + 1 :]
    if (
        whole.byte_length() > MAX_DIGITS
        or frac.byte_length() > MAX_DIGITS
        or unsigned_abs(exp) > MAX_EXP
    ):
        return None
    var d = Big.from_digits(String(whole, frac))
    return f.read(s.startswith("-"), d, exp - frac.byte_length())


def hex_value(c: Byte) -> UInt32:
    """The value of the hexadecimal digit `c`."""
    if c >= 97:
        return UInt32(c - 87)
    if c >= 65:
        return UInt32(c - 55)
    return UInt32(c - 48)


def read_lit(e: UInt32, m: UInt32, s: StringSpan) raises -> Optional[UInt128]:
    """The bits that the float literal `s` reads as at `float<e,m>`, before
    the check that `s` is their spelling: `None` for hexadecimal bits of a
    format wider than 128 bits, and raises why not, when it reads as none."""
    var width = 1 + UInt64(e) + UInt64(m)
    if s.startswith("0x"):
        var digits = s[byte=2:].as_bytes()
        var n = hex_digits(e, m)
        if UInt64(len(digits)) != n:
            raise Error(
                String(
                    "the bits of a ",
                    width,
                    "-bit float are ",
                    n,
                    " hexadecimal digits",
                )
            )
        var spare = (4 - width % 4) % 4
        if hex_value(digits[0]) >> UInt32(4 - spare) != 0:
            raise Error(String(s, " does not fit ", width, " bits"))
        if width > 128:
            return None
        var v = UInt128(0)
        for c in digits:
            v = (v << 4) | UInt128(hex_value(c))
        return v
    if not has_decimals(e, m):
        raise Error(
            String(
                "a float of ",
                width,
                " bits with ",
                e,
                " exponent bits has no decimals: write its bits after 0x",
            )
        )
    var r = read_decimal(Format(e, m), s)
    if not r:
        raise Error(
            String(
                s,
                " has too many digits, or too large an exponent, to spell a",
                " float",
            )
        )
    return r


def read_float(e: UInt32, m: UInt32, s: StringSpan) -> Optional[UInt128]:
    """The bits that the float literal `s` reads as at `float<e,m>`, a
    format of at most 128 bits, before the check that `s` is their spelling
    (`readFloatLit` in `lean/Koan/Core/FloatText.lean`)."""
    if not is_float_lit(s):
        return None
    try:
        return read_lit(e, m, s)
    except:
        return None


def float_constant(
    e: UInt32, m: UInt32, s: StringSpan
) raises -> Optional[UInt128]:
    """The bits that the float literal `s` spells at `float<e,m>`: `None`
    when it spells some, but the format is wider than 128 bits; and raises
    why not, when it spells none."""
    if not is_float_lit(s):
        raise Error(String(s, " is not a float literal"))
    var r = read_lit(e, m, s)
    if not r:
        return None
    var b = r.value()
    var spelling = spell_float(e, m, b)
    if spelling == s:
        return b
    raise Error(String(s, " is written ", spelling))
