"""Aggregates that pass by value, checked against gcc (#53's stage 6,
`docs/decisions/x86-64-backend-abi.md#aggregates`): monk functions and C
functions share System V's convention for structures, so a C caller
built by gcc passes its structures to exported monk functions with
`byval` parameters, and takes back what those with `sret` results return,
in registers and in memory, with integer, SSE and x87 eightbytes, and a
structure aligned to 32 bytes. The module is parsed without validation,
which accepts the markers from #53's stage 4.
"""

from std.testing import TestSuite, assert_equal

from monk_x86_64.files import write_file
from common import parse_ok
from x86_64_byvalue_common import LAYOUTS, WORDS
from x86_64_common import compiled
from x86_64_run import built_program, fresh_dir, run

comptime FUNCS = """func export @c_mix_a(%s: ptr byval(@mix)) -> i32 {
^e:
  %a: i32 = load nonatomic %s @0
  ret %a @0
}

func export @c_mix_b(%x: i64, %s: ptr byval(@mix)) -> f32 {
^e:
  %four: i64 = const 4 @0
  %q: ptr = ptradd %s, %four @0
  %b: f32 = load nonatomic %q @0
  ret %b @0
}

func export @c_mix_c(%y: f64, %s: ptr byval(@mix)) -> f64 {
^e:
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %s, %eight @0
  %c: f64 = load nonatomic %q @0
  ret %c @0
}

func export @c_big(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %s: ptr byval(@big)) -> i64 {
^e:
  %five: i64 = const 5 @0
  %w: i64 = call @words %s, %five @0
  %r: i64 = add %w, %a @0
  ret %r @0
}

func export @c_three(%s: ptr byval(@three)) -> i32 {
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

func export @c_wide(%a: i64, %s: ptr byval(@wide)) -> i64 {
^e:
  %eight: i64 = const 8 @0
  %w: i64 = call @words %s, %eight @0
  %at: i64 = ptr_expose %s @0
  %m: i64 = const 31 @0
  %low: i64 = and %at, %m @0
  %r: i64 = add %w, %low @0
  ret %r @0
}

func export @c_mk_mix(%a: i32, %b: f32, %c: f64) -> ptr sret(@mix) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  store nonatomic %c, %w @0
  ret %p @0
}

func export @c_mk_big(%x: i64) -> ptr sret(@big) {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %x @0
  ret %p @0
}

func export @c_mk_three(%a: i32, %b: i32, %c: i32) -> ptr sret(@three) {
^e:
  %p: ptr = alloca stack i32 3 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  store nonatomic %c, %w @0
  ret %p @0
}

func export @c_mk_ld(%lo: i64, %hi: i16) -> ptr sret(@ld) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %lo, %p @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %p, %eight @0
  store nonatomic %hi, %q @0
  ret %p @0
}
"""
"""The exported monk functions that the C host calls."""

comptime HOST = """#include <stdint.h>
#include <stdio.h>

struct mix { int32_t a; float b; double c; };
struct big { int64_t w[5]; };
struct three { int32_t a, b, c; };
struct wide { _Alignas(32) int64_t w[8]; };
struct ld { long double x; };

int32_t c_mix_a(struct mix);
float c_mix_b(int64_t, struct mix);
double c_mix_c(double, struct mix);
int64_t c_big(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, struct big);
int32_t c_three(struct three);
int64_t c_wide(int64_t, struct wide);
struct mix c_mk_mix(int32_t, float, double);
struct big c_mk_big(int64_t);
struct three c_mk_three(int32_t, int32_t, int32_t);
struct ld c_mk_ld(int64_t, int16_t);

#define CHECK(c) do { if (!(c)) { printf("failed: %s\\n", #c); return 1; } } while (0)

int main(void) {
    struct mix m = { -7, 1.5f, 2.25 };
    CHECK(c_mix_a(m) == -7);
    CHECK(c_mix_b(9, m) == 1.5f);
    CHECK(c_mix_c(0.5, m) == 2.25);
    struct big b = { { 1, 2, 3, 4, 5 } };
    CHECK(c_big(100, 0, 0, 0, 0, 0, b) == 115);
    struct three t = { 1, 20, 300 };
    CHECK(c_three(t) == 321);
    struct wide w = { { 1, 2, 3, 4, 5, 6, 7, 8 } };
    CHECK(c_wide(0, w) == 36);
    struct mix n = c_mk_mix(42, -0.75f, 1e300);
    CHECK(n.a == 42 && n.b == -0.75f && n.c == 1e300);
    struct big g = c_mk_big(7);
    CHECK(g.w[0] == 7 && g.w[1] == 17 && g.w[4] == 47);
    struct three h = c_mk_three(-1, 2, -3);
    CHECK(h.a == -1 && h.b == 2 && h.c == -3);
    struct ld l = c_mk_ld((int64_t)0xc000000000000000ULL, 0x4000);
    CHECK(l.x == 3.0L);
    return 0;
}
"""
"""A C caller of each exported function, built by gcc."""


def test_gcc_passes_structures_to_monk_functions_by_value() raises:
    var text = String(LAYOUTS, WORDS, FUNCS, "\nlocs {\n  @0 = unknown\n}\n")
    var p = compiled(parse_ok(text))
    var dir = fresh_dir("byvalue-c")
    var obj = built_program(p, String(dir, "/module")).object
    var source = String(dir, "/host.c")
    write_file(source, HOST)
    var host = String(dir, "/host")
    var linked = run("gcc", ["-o", host, source, obj])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, String(observed.stdout, observed.stderr))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
