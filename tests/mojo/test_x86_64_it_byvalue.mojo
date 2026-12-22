"""Aggregates that pass by value between monk functions, built and run
(#53's stage 6, `docs/decisions/x86-64-backend-abi.md#aggregates`): a
`byval` parameter is the callee's own copy, in registers or on the stack
by its classes, and an `sret` result is fresh memory of the caller's, on
each call, that the callee's aggregate is copied into. The module is
parsed without validation, which accepts the markers from #53's stage 4.
"""

from std.testing import TestSuite, assert_equal

from common import parse_ok
from x86_64_byvalue_common import LAYOUTS, WORDS
from x86_64_run import built, fresh_dir, run


def values(vs: List[String]) -> String:
    """What a run prints for the results `vs`."""
    var out = String('{"values":[')
    for i in range(len(vs)):
        if i > 0:
            out += ","
        out += String('"', vs[i], '"')
    return out + "]}\n"


def ran(name: String, funcs: String, args: List[String]) raises -> String:
    """Builds the module of `funcs`, with the layouts and helpers, runs it
    with `args`, checks that it exited with 0, and gives what it printed."""
    var text = String(LAYOUTS, WORDS, funcs, "\nlocs {\n  @0 = unknown\n}\n")
    var exe = String(fresh_dir(String("byvalue-", name)), "/", name)
    _ = built(parse_ok(text), exe)
    var r = run(exe, args)
    assert_equal(r.status, 0, String(r.stderr, "\n", text))
    return r.stdout


def test_a_pair_in_registers_is_the_callee_own_copy() raises:
    var out = ran(
        "pair",
        """func @sum(%s: ptr byval(@pair)) -> i64 {
^e:
  %two: i64 = const 2 @0
  %r: i64 = call @words %s, %two @0
  %z: i64 = const 0 @0
  store nonatomic %z, %s @0
  ret %r @0
}

func @pair_sum(%x: i64, %y: i64) -> i64, i64 {
^e:
  %p: ptr = alloca stack i8 16 align(8) @0
  store nonatomic %x, %p @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %p, %eight @0
  store nonatomic %y, %q @0
  %r: i64 = call @sum %p @0
  %back: i64 = load nonatomic %p @0
  ret %r, %back @0
}
""",
        ["@pair_sum", "3", "4"],
    )
    assert_equal(out, values(["7", "3"]))


def test_mixed_integer_and_float_fields_pass_in_both_kinds_of_register() raises:
    var out = ran(
        "mix",
        """func @parts(%a: i64, %s: ptr byval(@mix), %b: i64) -> i32, i32, i64, i64 {
^e:
  %x: i32 = load nonatomic %s @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %s, %four @0
  %y: i32 = load nonatomic %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %s, %eight @0
  %z: i64 = load nonatomic %w @0
  %ab: i64 = add %a, %b @0
  ret %x, %y, %z, %ab @0
}

func @mixed(%x: i32, %y: i32, %z: i64) -> i32, i32, i64, i64 {
^e:
  %p: ptr = alloca stack i8 16 align(8) @0
  store nonatomic %x, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  store nonatomic %y, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  store nonatomic %z, %w @0
  %one: i64 = const 1 @0
  %two: i64 = const 2 @0
  %a: i32, %b: i32, %c: i64, %d: i64 = call @parts %one, %p, %two @0
  ret %a, %b, %c, %d @0
}
""",
        ["@mixed", "-5", "1069547520", "4614253070214989087"],
    )
    assert_equal(out, values(["-5", "1069547520", "4614253070214989087", "3"]))


def test_twelve_bytes_pass_in_two_registers() raises:
    var out = ran(
        "three",
        """func @add3(%s: ptr byval(@three)) -> i32 {
^e:
  %a: i32 = load nonatomic %s @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %s, %four @0
  %b: i32 = load nonatomic %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %s, %eight @0
  %c: i32 = load nonatomic %w @0
  %ab: i32 = add %a, %b @0
  %r: i32 = add %ab, %c @0
  ret %r @0
}

func @three_sum(%a: i32, %b: i32, %c: i32) -> i32 {
^e:
  %p: ptr = alloca stack i32 3 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  store nonatomic %c, %w @0
  %r: i32 = call @add3 %p @0
  ret %r @0
}
""",
        ["@three_sum", "100", "20", "3"],
    )
    assert_equal(out, values(["123"]))


def test_a_large_aggregate_passes_on_the_stack_after_full_registers() raises:
    var out = ran(
        "big",
        """func @bigsum(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %s: ptr byval(@big), %g: i64) -> i64 {
^e:
  %five: i64 = const 5 @0
  %w: i64 = call @words %s, %five @0
  %z: i64 = const 0 @0
  store nonatomic %z, %s @0
  %ab: i64 = add %a, %b @0
  %cd: i64 = add %c, %d @0
  %ef: i64 = add %e, %f @0
  %t1: i64 = add %ab, %cd @0
  %t2: i64 = add %ef, %g @0
  %t3: i64 = add %t1, %t2 @0
  %r: i64 = add %t3, %w @0
  ret %r @0
}

func @big_sum(%base: i64) -> i64, i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %base @0
  %one: i64 = const 1 @0
  %r: i64 = call @bigsum %one, %one, %one, %one, %one, %one, %p, %one @0
  %back: i64 = load nonatomic %p @0
  ret %r, %back @0
}
""",
        ["@big_sum", "1000"],
    )
    # 7 ones and 5000 + 0 + 10 + 20 + 30 + 40.
    assert_equal(out, values(["5107", "1000"]))


def test_an_over_aligned_aggregate_keeps_its_alignment() raises:
    var out = ran(
        "aligned",
        """func @wsum(%a: i64, %s: ptr byval(@wide)) -> i64, i64 {
^e:
  %eight: i64 = const 8 @0
  %w: i64 = call @words %s, %eight @0
  %at: i64 = ptr_expose %s @0
  %m: i64 = const 31 @0
  %low: i64 = and %at, %m @0
  ret %w, %low @0
}

func @osum(%s: ptr byval(@over)) -> i64, i64 {
^e:
  %two: i64 = const 2 @0
  %w: i64 = call @words %s, %two @0
  %at: i64 = ptr_expose %s @0
  %m: i64 = const 31 @0
  %low: i64 = and %at, %m @0
  ret %w, %low @0
}

func @aligned(%base: i64) -> i64, i64, i64, i64 {
^e:
  %p: ptr = alloca stack i64 8 align(32) @0
  %n: i64 = const 8 @0
  %u: i64 = call @fill %p, %n, %base @0
  %one: i64 = const 1 @0
  %w: i64, %wl: i64 = call @wsum %one, %p @0
  %o: i64, %ol: i64 = call @osum %p @0
  ret %w, %wl, %o, %ol @0
}
""",
        ["@aligned", "1"],
    )
    # 8 + 280 for the eight words, 1 + 11 for the first two.
    assert_equal(out, values(["288", "0", "12", "0"]))


def test_sret_results_are_fresh_memory_on_every_call() raises:
    var out = ran(
        "sret",
        """func @mkpair(%x: i64, %y: i64) -> ptr sret(@pair) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %x, %p @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %p, %eight @0
  store nonatomic %y, %q @0
  ret %p @0
}

func @mkbig(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64) -> ptr sret(@big) {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %g @0
  ret %p @0
}

func @pairs(%n: i64) -> i64, i64, i64, i64 {
^e:
  %z: i64 = const 0 @0
  %first: ptr = call @mkpair %z, %z @0
  br ^l(%z, %first) @0
^l(%i: i64, %keep: ptr):
  %q: ptr = call @mkpair %i, %n @0
  %one: i64 = const 1 @0
  %i1: i64 = add %i, %one @0
  %more: i1 = icmp slt %i1, %n @0
  cond_br %more, ^l(%i1, %q), ^d(%keep, %q) @0
^d(%a: ptr, %b: ptr):
  %va: i64 = load nonatomic %a @0
  %vb: i64 = load nonatomic %b @0
  %eight: i64 = const 8 @0
  %b8: ptr = ptradd %b, %eight @0
  %vc: i64 = load nonatomic %b8 @0
  %one2: i64 = const 1 @0
  %g: ptr = call @mkbig %one2, %one2, %one2, %one2, %one2, %one2, %n @0
  %five: i64 = const 5 @0
  %w: i64 = call @words %g, %five @0
  ret %va, %vb, %vc, %w @0
}
""",
        ["@pairs", "3"],
    )
    # 3 + 13 + 23 + 33 + 43.
    assert_equal(out, values(["1", "2", "3", "115"]))


def test_an_x87_sret_result_comes_back_in_st0() raises:
    var out = ran(
        "ld",
        """func @one(%lo: i64, %hi: i16) -> ptr sret(@ld) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %lo, %p @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %p, %eight @0
  store nonatomic %hi, %q @0
  ret %p @0
}

func @ld_bits(%lo: i64, %hi: i16) -> i64, i16 {
^e:
  %r: ptr = call @one %lo, %hi @0
  %a: i64 = load nonatomic %r @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %r, %eight @0
  %b: i16 = load nonatomic %q @0
  ret %a, %b @0
}
""",
        ["@ld_bits", "-4611686018427387904", "16384"],
    )
    # 3.0 as a long double: mantissa 0xc000000000000000, exponent 0x4000.
    assert_equal(out, values(["-4611686018427387904", "16384"]))


def test_a_tail_call_passes_its_own_copy_on() raises:
    var out = ran(
        "tail",
        """func @tsum(%s: ptr byval(@big)) -> i64 {
^e:
  %five: i64 = const 5 @0
  %w: i64 = call @words %s, %five @0
  ret %w @0
}

func @tpass(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %g: i64, %s: ptr byval(@big)) -> i64 {
^e:
  tail_call @tsum %s @0
}

func @tail(%base: i64) -> i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %base @0
  %one: i64 = const 1 @0
  %r: i64 = call @tpass %one, %one, %one, %one, %one, %one, %one, %p @0
  ret %r @0
}
""",
        ["@tail", "2"],
    )
    assert_equal(out, values(["110"]))


def test_calls_through_pointers_use_each_callee_convention() raises:
    var out = ran(
        "indirect",
        """func @sum(%s: ptr byval(@big)) -> i64 {
^e:
  %five: i64 = const 5 @0
  %w: i64 = call @words %s, %five @0
  ret %w @0
}

func @plain(%s: ptr) -> i64 {
^e:
  %one: i64 = const 1 @0
  %w: i64 = call @words %s, %one @0
  ret %w @0
}

func @mkpair(%x: i64, %y: i64) -> ptr sret(@pair) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %x, %p @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %p, %eight @0
  store nonatomic %y, %q @0
  ret %p @0
}

func @through(%base: i64) -> i64, i64, i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %base @0
  %f: ptr = funcaddr @sum @0
  %g: ptr = funcaddr @plain @0
  %a: i64 = call_indirect params(ptr) results(i64) %f, %p @0
  %b: i64 = call_indirect params(ptr) results(i64) %g, %p @0
  %m: ptr = funcaddr @mkpair @0
  %r: ptr = call_indirect params(i64, i64) results(ptr) %m, %base, %five @0
  %eight: i64 = const 8 @0
  %r8: ptr = ptradd %r, %eight @0
  %c: i64 = load nonatomic %r8 @0
  ret %a, %b, %c @0
}
""",
        ["@through", "1"],
    )
    assert_equal(out, values(["105", "1", "5"]))


def test_a_large_sret_result_beside_a_byval_argument() raises:
    var out = ran(
        "scale",
        """func @scale(%s: ptr byval(@big), %k: i64) -> ptr sret(@big) {
^e:
  %z: i64 = const 0 @0
  br ^l(%z) @0
^l(%i: i64):
  %e: i64 = const 8 @0
  %off: i64 = mul %i, %e @0
  %q: ptr = ptradd %s, %off @0
  %v: i64 = load nonatomic %q @0
  %w: i64 = mul %v, %k @0
  store nonatomic %w, %q @0
  %one: i64 = const 1 @0
  %i1: i64 = add %i, %one @0
  %five: i64 = const 5 @0
  %more: i1 = icmp slt %i1, %five @0
  cond_br %more, ^l(%i1), ^d @0
^d:
  ret %s @0
}

func @scaled(%base: i64, %k: i64) -> i64, i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %base @0
  %r: ptr = call @scale %p, %k @0
  %w: i64 = call @words %r, %five @0
  %v: i64 = call @words %p, %five @0
  ret %w, %v @0
}
""",
        ["@scaled", "1", "3"],
    )
    assert_equal(out, values(["315", "105"]))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
