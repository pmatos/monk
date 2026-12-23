"""The layouts and helper functions that the tests of aggregates passed by
value share (`test_x86_64_it_byvalue.mojo`, `test_x86_64_it_byvalue_c.mojo`,
`test_x86_64_it_byvalue_cc.mojo`).
"""

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.module import Module
from monk_ir.verify.module import verify

from common import parse_ok


def valid(text: String) raises -> Module:
    """Parses a module and checks that monk_ir's verifier accepts it, or
    fails the test with every diagnostic."""
    var m = parse_ok(text)
    var ds = verify(m, core_registry())
    if len(ds) == 0:
        return m^
    var shown = String()
    for d in ds:
        shown += String(d.message, "\n")
    raise Error(String("the verifier rejects the module:\n", shown, text))


comptime LAYOUTS = """aggregate @pair() memory(0) size(16) align(8) field(0, i64) field(8, i64) {
}

aggregate @mix() memory(0) size(16) align(8) field(0, i32) field(4, f32) field(8, f64) {
}

aggregate @big() memory(0) size(40) align(8) field(0, i64, 5) {
}

aggregate @three() memory(0) size(12) align(4) field(0, i32, 3) {
}

aggregate @wide() memory(0) size(64) align(32) field(0, i64, 8) {
}

aggregate @over() memory(0) size(16) align(32) field(0, i64, 2) {
}

aggregate @ld() memory(0) size(16) align(16) field(0, float(15, 64)) {
}

"""
"""The layouts every test's module declares."""

comptime WORDS = """func @words(%s: ptr, %n: i64) -> i64 {
^e:
  %z: i64 = const 0 @0
  br ^l(%z, %z) @0
^l(%i: i64, %acc: i64):
  %e: i64 = const 8 @0
  %off: i64 = mul %i, %e @0
  %q: ptr = ptradd %s, %off @0
  %v: i64 = load nonatomic %q @0
  %acc1: i64 = add %acc, %v @0
  %one: i64 = const 1 @0
  %i1: i64 = add %i, %one @0
  %more: i1 = icmp slt %i1, %n @0
  cond_br %more, ^l(%i1, %acc1), ^d(%acc1) @0
^d(%r: i64):
  ret %r @0
}

func @fill(%s: ptr, %n: i64, %base: i64) -> i64 {
^e:
  %z: i64 = const 0 @0
  br ^l(%z) @0
^l(%i: i64):
  %e: i64 = const 8 @0
  %off: i64 = mul %i, %e @0
  %q: ptr = ptradd %s, %off @0
  %ten: i64 = const 10 @0
  %t: i64 = mul %i, %ten @0
  %v: i64 = add %t, %base @0
  store nonatomic %v, %q @0
  %one: i64 = const 1 @0
  %i1: i64 = add %i, %one @0
  %more: i1 = icmp slt %i1, %n @0
  cond_br %more, ^l(%i1), ^d @0
^d:
  ret %z @0
}

"""
"""`@words` sums the first `%n` eightbytes at `%s`; `@fill` stores
`10 * i + %base` in the `i`-th."""
