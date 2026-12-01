"""Powers of two in decimal, in time `n log n`, so that a constant of
millions of digits is checked against its width without converting it to
binary (pmatos/funk#37): the port of funk's `ir/int/decimal.rs`.

funk kept the last power that it built in a thread-local cache, since a
module's constants near a limit mostly share a width. Mojo has no
thread-local storage, so monk builds the power each time; only the time
differs.
"""

from std.bit import count_leading_zeros

from monk_ir.ir.ntt import P, square as ntt_square
from monk_sys.panic import panic

comptime BASE: UInt64 = 100_000
"""The limbs are base-10^5 digits. A square of `n` limbs then has
coefficients below `n 10^10`, under the transform's prime for every `n`
below 1.8 billion: every power `2^k` with `k < 2^32` stays well inside."""

comptime BASE_DIGITS = 5
"""The decimal digits of a limb."""


def cmp_pow2(digits: StringSpan, k: UInt64) -> Int:
    """How the value of `digits`, a canonical decimal spelling, compares with
    `2^k`: -1 below, 0 equal, 1 above."""
    var p = pow2(k)
    var bytes = digits.as_bytes()
    var n = len(bytes)
    var limbs = (n + BASE_DIGITS - 1) // BASE_DIGITS
    # With no leading zero, the top limb of `digits` is not zero, except in
    # "0", which is below every power anyway.
    if limbs != len(p):
        return -1 if limbs < len(p) else 1
    for i in range(limbs - 1, -1, -1):
        var end = n - i * BASE_DIGITS
        var start = max(end - BASE_DIGITS, 0)
        var v: UInt64 = 0
        for j in range(start, end):
            v = v * 10 + UInt64(bytes[j] - 48)
        if v != p[i]:
            return -1 if v < p[i] else 1
    return 0


def pow2(k: UInt64) -> List[UInt64]:
    """`2^k` as base-10^5 limbs, lowest first, by squaring and doubling along
    the bits of `k`."""
    var x: List[UInt64] = [1]
    var bits = 64 - Int(count_leading_zeros(k))
    for bit in range(bits - 1, -1, -1):
        x = square(x)
        if (k >> UInt64(bit)) & 1 == 1:
            for i in range(len(x)):
                x[i] *= 2
            x = carry(x^)
    return x^


def square(x: List[UInt64]) -> List[UInt64]:
    """The square of the limbs `x`."""
    var largest = UInt128((BASE - 1) * (BASE - 1))
    if UInt128(len(x)) * largest >= UInt128(P):
        panic(String(len(x), " limbs are too many to square exactly"))
    return carry(ntt_square(x))


def carry(var coefficients: List[UInt64]) -> List[UInt64]:
    """Base-10^5 limbs from coefficients that may exceed the base."""
    var c: UInt64 = 0
    for i in range(len(coefficients)):
        var v = coefficients[i] + c
        coefficients[i] = v % BASE
        c = v // BASE
    while c != 0:
        coefficients.append(c % BASE)
        c //= BASE
    while len(coefficients) > 0 and coefficients[len(coefficients) - 1] == 0:
        _ = coefficients.pop()
    return coefficients^


def pow2_digits(k: UInt64) -> String:
    """The decimal digits of `2^k`."""
    var limbs = pow2(k)
    var out = String(limbs[len(limbs) - 1])
    for i in range(len(limbs) - 2, -1, -1):
        var s = String(limbs[i])
        for _ in range(BASE_DIGITS - s.byte_length()):
            out += "0"
        out += s
    return out^
