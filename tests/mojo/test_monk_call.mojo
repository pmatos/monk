"""Calls between monk functions (pmatos/funk#20), run natively at every width the
backend lowers: direct recursion (factorial and Fibonacci), mutual
recursion (even and odd), a call with no result, and callees whose names
are not words. Recursion stays shallow: each input recurses at most 20
deep. `test_monk_call_args.mojo` has the calls with more than six
arguments and the spec's example module. The port of funk's
`crates/funk/tests/call.rs`.
"""

from std.testing import TestSuite, assert_equal

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, module, spell, wrap
from monk_common_a import fill


def fact_text(w: UInt32) -> String:
    """A recursive factorial at `iW`, with no flags: `%n` times the
    factorial of `%n - 1` while `%n` is above zero, read as signed, and 1
    otherwise. `%n` is used again after the call, so the caller's slots
    must survive it."""
    return fill(
        """func @fact_{w}(%n: i{w}) -> i{w} {
^entry:
  %zero: i{w} = const {zero} @0
  %more: i1 = icmp sgt %n, %zero @0
  cond_br %more, ^rec, ^base @0
^rec:
  %one: i{w} = const {one} @0
  %m: i{w} = sub %n, %one @0
  %f: i{w} = call @fact_{w} %m @0
  %p: i{w} = mul %n, %f @0
  ret %p @0
^base:
  %b: i{w} = const {one} @0
  ret %b @0
}
""",
        ["w", "zero", "one"],
        [String(w), spell(w, 0), spell(w, 1)],
    )


def fact(w: UInt32, n: Int128) -> Int128:
    """The factorial of `n` at `iW`, wrapped: 1 when `n` is not above
    zero."""
    if n > 0:
        return wrap(w, n * fact(w, n - 1))
    return wrap(w, 1)


def fib_text(w: UInt32) -> String:
    """A recursive Fibonacci at `iW`: `%n` when it is at most 1 read as
    unsigned, and otherwise the sum of the two calls before it."""
    return fill(
        """func @fib_{w}(%n: i{w}) -> i{w} {
^entry:
  %one: i{w} = const {one} @0
  %small: i1 = icmp ule %n, %one @0
  cond_br %small, ^base, ^rec @0
^base:
  ret %n @0
^rec:
  %a: i{w} = sub %n, %one @0
  %b: i{w} = sub %a, %one @0
  %fa: i{w} = call @fib_{w} %a @0
  %fb: i{w} = call @fib_{w} %b @0
  %s: i{w} = add %fa, %fb @0
  ret %s @0
}
""",
        ["w", "one"],
        [String(w), spell(w, 1)],
    )


def fib(w: UInt32, n: Int128) -> Int128:
    """The `n`-th Fibonacci number at `iW`, wrapped, for a small `n`."""
    var a = Int128(0)
    var b = Int128(1)
    var i = Int128(0)
    while i < n:
        var s = a + b
        a = b
        b = s
        i += 1
    return wrap(w, a)


def parity_half(
    w: UInt32, name: String, other: String, at_zero: String
) -> String:
    return fill(
        """func @{name}_{w}(%n: i{w}) -> i1 {
^entry:
  %zero: i{w} = const {zero} @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^stop, ^more @0
^stop:
  %r: i1 = const {at_zero} @0
  ret %r @0
^more:
  %one: i{w} = const {one} @0
  %m: i{w} = sub %n, %one @0
  %o: i1 = call @{other}_{w} %m @0
  ret %o @0
}
""",
        ["name", "other", "at_zero", "w", "zero", "one"],
        [name, other, at_zero, String(w), spell(w, 0), spell(w, 1)],
    )


def parity_text(w: UInt32) -> String:
    """`@even_W` and `@odd_W`, which call each other on `%n - 1` until
    `%n` is zero."""
    return String(
        parity_half(w, "even", "odd", "true"),
        "\n",
        parity_half(w, "odd", "even", "false"),
    )


def small(w: UInt32, start: Int128) -> List[Int128]:
    """Small inputs of `iW` that recurse at most 20 deep, from `start` up:
    the boundary values among them and some between."""
    var res = List[Int128]()
    for n in boundaries(w):
        if n <= 20:
            res.append(n)
    var more: List[Int128] = [2, 3, 5, 7, 10, 12, 13, 15, 16, 17, 20]
    for n in more:
        if wrap(w, n) == n and n not in res:
            res.append(n)
    var kept = List[Int128]()
    for n in res:
        if n >= start:
            kept.append(n)
    return kept^


def run(exe: String, name: String, w: UInt32, n: Int128, want: String) raises:
    expect(exe, [String("@", name, "_", w), spell(w, n)], [want])


def shown(vals: List[Int128]) -> String:
    """`vals` as Rust's `{:?}` writes them."""
    var parts = List[String]()
    for v in vals:
        parts.append(String(v))
    return String("[", String(", ").join(parts), "]")


def test_the_models_give_what_the_definitions_give() raises:
    assert_equal(fact(64, 5), 120)
    assert_equal(fact(64, 20), 2_432_902_008_176_640_000)
    assert_equal(fact(8, 6), wrap(8, 720))
    assert_equal(fact(32, -128), 1)
    assert_equal(fact(1, 0), -1)
    assert_equal(fib(64, 10), 55)
    assert_equal(fib(8, 15), wrap(8, 610))
    assert_equal(fib(1, 1), -1)
    assert_equal(
        shown(small(8, 0)), "[0, 1, 2, 3, 5, 7, 10, 12, 13, 15, 16, 17, 20]"
    )
    assert_equal(shown(small(1, Int128.min)), "[0, -1]")


def test_factorial_and_fibonacci_call_themselves_at_every_width() raises:
    for w in one_register():
        var exe = build(
            String("call-rec-", w),
            module([fact_text(w), fib_text(w)]),
        )
        # Every input at or below zero returns at once: the minimum too.
        for n in small(w, Int128.min):
            run(exe, "fact", w, n, spell(w, fact(w, n)))
        for n in small(w, 0):
            run(exe, "fib", w, n, spell(w, fib(w, n)))
        if w == 1:
            run(exe, "fib", w, -1, "true")


def test_even_and_odd_call_each_other_at_every_width() raises:
    for w in one_register():
        var exe = build(String("call-parity-", w), module([parity_text(w)]))
        var inputs: List[Int128]
        if w == 1:
            inputs = [0, -1]
        else:
            inputs = small(w, 0)
        for n in inputs:
            var even = n % 2 == 0
            run(exe, "even", w, n, spell(1, Int128(-1) if even else 0))
            run(exe, "odd", w, n, spell(1, Int128(0) if even else -1))


def test_a_call_with_no_result_runs_and_the_caller_s_values_survive_it() raises:
    for w in one_register():
        var text = fill(
            """func @nothing() {
^entry:
  ret @0
}

func @sink(%x: {t}, %y: {t}) {
^entry:
  %a: {t} = add %x, %y @0
  %b: {t} = mul %a, %a @0
  ret @0
}

func @keep(%a: {t}, %b: {t}) -> {t} {
^entry:
  %s: {t} = add %a, %b @0
  call @sink %s, %b @0
  call @nothing @0
  call @sink %b, %b @0
  %d: {t} = sub %s, %b @0
  ret %d @0
}
""",
            ["t"],
            [String("i", w)],
        )
        var exe = build(String("call-none-", w), module([text]))
        expect(exe, ["@nothing"], List[String]())
        for a in boundaries(w):
            for b in boundaries(w):
                var sa = spell(w, a)
                var sb = spell(w, b)
                expect(exe, ["@sink", sa, sb], List[String]())
                expect(exe, ["@keep", sa, sb], [sa])


def test_a_callee_whose_name_is_not_a_word_is_called_by_its_symbol() raises:
    for w in one_register():
        var text = fill(
            """func @"1"(%x: {t}) -> {t} {
^entry:
  %one: {t} = const {one} @0
  %y: {t} = add %x, %one @0
  ret %y @0
}

func @_end(%x: {t}) -> {t} {
^entry:
  %y: {t} = call @"1" %x @0
  ret %y @0
}

func @"a b"(%x: {t}) -> {t} {
^entry:
  %y: {t} = call @_end %x @0
  %z: {t} = call @"1" %y @0
  ret %z @0
}
""",
            ["t", "one"],
            [String("i", w), spell(w, 1)],
        )
        var exe = build(String("call-names-", w), module([text]))
        for v in boundaries(w):
            var s = spell(w, v)
            expect(exe, ['@"1"', s], [spell(w, wrap(w, v + 1))])
            expect(exe, ["@_end", s], [spell(w, wrap(w, v + 1))])
            expect(exe, ['@"a b"', s], [spell(w, wrap(w, v + 2))])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
