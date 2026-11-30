"""Squaring of polynomials by a number-theoretic transform over the prime
`P = 2^64 - 2^32 + 1`, in time `n log n`: the port of funk's `ir/int/ntt.rs`.

`P - 1 = 2^32 (2^32 - 1)`, so the field has a root of unity of every order
`2^k` up to `2^32`, and `2^64 = 2^32 - 1 (mod P)` makes reduction a few
shifts and adds.
"""

comptime P: UInt64 = 0xFFFFFFFF00000001
"""The prime `2^64 - 2^32 + 1`."""

comptime EPS: UInt64 = 0xFFFFFFFF
"""`2^64 - P`, so that `2^64 = EPS (mod P)`."""

comptime GENERATOR: UInt64 = 7
"""A quadratic non-residue mod `P`, so that `7^((P - 1) / 2^k)` has order
exactly `2^k`."""


def square(a: List[UInt64]) -> List[UInt64]:
    """The coefficients of `a(x)^2`, where `a` lists the coefficients of
    `a(x)`, lowest first. They are exact only while each is below `P`; the
    caller keeps them there."""
    if len(a) == 0:
        return List[UInt64]()
    var length = 2 * len(a) - 1
    var n = 1
    while n < length:
        n *= 2
    var r = roots(n)
    var f = a.copy()
    f.resize(n, 0)
    transform(f, r)
    for i in range(n):
        f[i] = mul(f[i], f[i])
    # A second forward transform gives n times the coefficients, in the
    # order 0, n - 1, ..., 1.
    transform(f, r)
    var lo = 1
    var hi = n - 1
    while lo < hi:
        f.swap_elements(lo, hi)
        lo += 1
        hi -= 1
    f.resize(length, 0)
    var inv_n = pow(UInt64(n), P - 2)
    for i in range(length):
        f[i] = mul(f[i], inv_n)
    return f^


def roots(n: Int) -> List[UInt64]:
    """The twiddle factors of every stage of a transform of length `n`: for
    each power of two `h < n`, `roots[h + k]` is `w^k` for `k < h`, where
    `w` has order `2h`."""
    var out = List[UInt64](length=n, fill=0)
    var half = n // 2
    if half == 0:
        return out^
    var w = pow(GENERATOR, (P - 1) // UInt64(n))
    var x: UInt64 = 1
    for i in range(half, n):
        out[i] = x
        x = mul(x, w)
    for i in range(half - 1, 0, -1):
        out[i] = out[2 * i]
    return out^


def transform(mut f: List[UInt64], roots: List[UInt64]):
    """The transform in place: `f[k]` becomes `sum_j f[j] w^(jk)`, where `w`
    has order `len(f)`, a power of two."""
    var n = len(f)
    var j = 0
    for i in range(1, n):
        var bit = n >> 1
        while j & bit != 0:
            j ^= bit
            bit >>= 1
        j |= bit
        if i < j:
            f.swap_elements(i, j)
    var half = 1
    while half < n:
        var start = 0
        while start < n:
            for k in range(half):
                var u = f[start + k]
                var v = mul(f[start + half + k], roots[half + k])
                f[start + k] = add(u, v)
                f[start + half + k] = sub(u, v)
            start += 2 * half
        half *= 2


def add(a: UInt64, b: UInt64) -> UInt64:
    """`a + b mod P`, for `a` and `b` below `P`."""
    var s = a + b
    if s < a:
        # a + b - 2^64 + EPS = a + b - P, which is below P.
        return s + EPS
    if s >= P:
        return s - P
    return s


def sub(a: UInt64, b: UInt64) -> UInt64:
    """`a - b mod P`, for `a` and `b` below `P`."""
    if a >= b:
        return a - b
    return P - (b - a)


def mul(a: UInt64, b: UInt64) -> UInt64:
    """`a b mod P`."""
    return reduce(UInt128(a) * UInt128(b))


def reduce(x: UInt128) -> UInt64:
    """`x mod P`, from `x = lo + hl 2^64 + hh 2^96 = lo + hl EPS - hh`, since
    `2^96 = -1 (mod P)`."""
    var lo = UInt64(x & 0xFFFFFFFFFFFFFFFF)
    var hi = UInt64(x >> 64)
    var hh = hi >> 32
    var hl = hi & EPS
    var t = lo - hh
    if lo < hh:
        # The wrapped value is 2^64 = EPS too much, and at least 2^64 - 2^32.
        t -= EPS
    var s = t + hl * EPS
    if s < t:
        s += EPS
    if s >= P:
        return s - P
    return s


def pow(var base: UInt64, var exp: UInt64) -> UInt64:
    """`base^exp mod P`."""
    var acc: UInt64 = 1
    while exp > 0:
        if exp & 1 == 1:
            acc = mul(acc, base)
        base = mul(base, base)
        exp >>= 1
    return acc
