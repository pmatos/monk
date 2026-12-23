"""Aggregates that pass by value to and from C functions, built by gcc
(#53's stage 7, `docs/decisions/x86-64-backend-abi.md#aggregates`): a monk
function calls C functions that take structures by value and return them,
in registers and in memory, with integer, SSE and x87 eightbytes and a
structure aligned to 32 bytes, directly and through a pointer; and C calls
back monk functions that take and return structures through function
pointers. The module is parsed without validation, which accepts the
markers from #53's stage 4.
"""

from std.testing import TestSuite, assert_equal

from monk_x86_64.files import write_file
from common import parse_ok
from x86_64_byvalue_common import LAYOUTS, WORDS
from x86_64_common import compiled
from x86_64_run import fresh_dir, run

comptime EXTERNS = """extern @take_mix(%s: ptr byval(@mix)) -> i64 {
}

extern @take_big(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64, %s: ptr byval(@big)) -> i64 {
}

extern @take_three(%s: ptr byval(@three)) -> i64 {
}

extern @take_wide(%x: i64, %s: ptr byval(@wide)) -> i64 {
}

extern @give_mix(%a: i32) -> ptr sret(@mix) {
}

extern @give_big(%x: i64) -> ptr sret(@big) {
}

extern @give_three(%a: i32) -> ptr sret(@three) {
}

extern @give_ld() -> ptr sret(@ld) {
}

extern @apply(%f: ptr, %p: ptr) -> i64 {
}

extern @apply_mk(%f: ptr) -> i64 {
}

"""
"""The C functions that the module calls."""

comptime FUNCS = """func export @m_mix() -> i64 {
^e:
  %p: ptr = alloca stack i64 2 @0
  %a: i32 = const 1 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  %b: f32 = const 2.5 @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  %c: f64 = const 300.0 @0
  store nonatomic %c, %w @0
  %r: i64 = call @take_mix %p @0
  ret %r @0
}

func export @m_big(%x: i64) -> i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %x @0
  %z: i64 = const 0 @0
  %r: i64 = call @take_big %x, %z, %z, %z, %z, %z, %p @0
  ret %r @0
}

func export @m_three(%a: i32) -> i64 {
^e:
  %p: ptr = alloca stack i32 3 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  store nonatomic %a, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  store nonatomic %a, %w @0
  %r: i64 = call @take_three %p @0
  ret %r @0
}

func export @m_wide(%x: i64) -> i64 {
^e:
  %p: ptr = alloca stack i64 8 align(32) @0
  %eight: i64 = const 8 @0
  %u: i64 = call @fill %p, %eight, %x @0
  %r: i64 = call @take_wide %x, %p @0
  ret %r @0
}

func export @m_mix_through() -> i64 {
^e:
  %p: ptr = alloca stack i64 2 @0
  %a: i32 = const 2 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  %b: f32 = const 0.5 @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  %c: f64 = const 7.0 @0
  store nonatomic %c, %w @0
  %f: ptr = funcaddr @take_mix @0
  %r: i64 = call_indirect params(ptr) results(i64) %f, %p @0
  ret %r @0
}

func export @m_give_mix_b(%a: i32) -> f32 {
^e:
  %r: ptr = call @give_mix %a @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %r, %four @0
  %b: f32 = load nonatomic %q @0
  ret %b @0
}

func export @m_give_mix_c(%a: i32) -> f64 {
^e:
  %r: ptr = call @give_mix %a @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %r, %eight @0
  %c: f64 = load nonatomic %q @0
  ret %c @0
}

func export @m_give_big(%x: i64) -> i64 {
^e:
  %r: ptr = call @give_big %x @0
  %five: i64 = const 5 @0
  %w: i64 = call @words %r, %five @0
  ret %w @0
}

func export @m_give_three(%a: i32) -> i32 {
^e:
  %r: ptr = call @give_three %a @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %r, %eight @0
  %c: i32 = load nonatomic %q @0
  ret %c @0
}

func export @m_give_ld_hi() -> i16 {
^e:
  %r: ptr = call @give_ld @0
  %eight: i64 = const 8 @0
  %q: ptr = ptradd %r, %eight @0
  %h: i16 = load nonatomic %q @0
  ret %h @0
}

func @sumbig(%s: ptr byval(@big)) -> i64 {
^e:
  %five: i64 = const 5 @0
  %w: i64 = call @words %s, %five @0
  %z: i64 = const 0 @0
  store nonatomic %z, %s @0
  ret %w @0
}

func @mkmix(%a: i32) -> ptr sret(@mix) {
^e:
  %p: ptr = alloca stack i64 2 @0
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  %b: f32 = const 0.25 @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  %c: f64 = const 9.0 @0
  store nonatomic %c, %w @0
  ret %p @0
}

func export @m_callback(%x: i64) -> i64, i64 {
^e:
  %p: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %p, %five, %x @0
  %f: ptr = funcaddr @sumbig @0
  %r: i64 = call @apply %f, %p @0
  %back: i64 = load nonatomic %p @0
  ret %r, %back @0
}

func export @m_callback_sret() -> i64 {
^e:
  %f: ptr = funcaddr @mkmix @0
  %r: i64 = call @apply_mk %f @0
  ret %r @0
}
"""
"""The monk functions that the C host calls."""

comptime HOST = """#include <stdint.h>
#include <stdio.h>

struct mix { int32_t a; float b; double c; };
struct big { int64_t w[5]; };
struct three { int32_t a, b, c; };
struct wide { _Alignas(32) int64_t w[8]; };
struct ld { long double x; };
struct pair { int64_t r, back; };

int64_t take_mix(struct mix m) {
    return m.a * 1000 + (int64_t)(m.b * 10) + (int64_t)m.c;
}
int64_t take_big(int64_t a, int64_t b, int64_t c, int64_t d, int64_t e,
                 int64_t f, struct big s) {
    int64_t t = a + b + c + d + e + f;
    for (int i = 0; i < 5; i++) t += s.w[i];
    s.w[0] = 0;
    return t;
}
int64_t take_three(struct three t) { return t.a + t.b * 10 + t.c * 100; }
int64_t take_wide(int64_t x, struct wide w) {
    int64_t t = x;
    for (int i = 0; i < 8; i++) t += w.w[i];
    return t + (int64_t)((uintptr_t)&w & 31);
}
struct mix give_mix(int32_t a) { return (struct mix){ a, 0.5f, 4.0 }; }
struct big give_big(int64_t x) {
    return (struct big){ { x, x + 1, x + 2, x + 3, x + 4 } };
}
struct three give_three(int32_t a) { return (struct three){ a, a + 1, a + 2 }; }
struct ld give_ld(void) { return (struct ld){ 3.0L }; }
int64_t apply(int64_t (*f)(struct big), struct big *p) { return f(*p) + 1; }
int64_t apply_mk(struct mix (*f)(int32_t)) {
    struct mix m = f(7);
    return m.a + (int64_t)(m.b * 4) + (int64_t)m.c;
}

int64_t m_mix(void);
int64_t m_big(int64_t);
int64_t m_three(int32_t);
int64_t m_wide(int64_t);
int64_t m_mix_through(void);
float m_give_mix_b(int32_t);
double m_give_mix_c(int32_t);
int64_t m_give_big(int64_t);
int32_t m_give_three(int32_t);
int16_t m_give_ld_hi(void);
struct pair m_callback(int64_t);
int64_t m_callback_sret(void);

#define CHECK(c) do { if (!(c)) { printf("failed: %s\\n", #c); return 1; } } while (0)

int main(void) {
    CHECK(m_mix() == 1325);
    /* 5 + (5 + 15 + 25 + 35 + 45). */
    CHECK(m_big(5) == 130);
    CHECK(m_three(3) == 333);
    /* 1 + (1 + 11 + ... + 71), and an aligned copy. */
    CHECK(m_wide(1) == 289);
    CHECK(m_mix_through() == 2012);
    CHECK(m_give_mix_b(1) == 0.5f);
    CHECK(m_give_mix_c(1) == 4.0);
    CHECK(m_give_big(10) == 60);
    CHECK(m_give_three(4) == 6);
    CHECK(m_give_ld_hi() == 0x4000);
    struct pair p = m_callback(2);
    CHECK(p.r == 111 && p.back == 2);
    CHECK(m_callback_sret() == 17);
    return 0;
}
"""
"""The C side: the functions the module calls, and a main that calls the
module."""


def test_monk_and_gcc_pass_structures_both_ways() raises:
    var text = String(
        LAYOUTS, EXTERNS, WORDS, FUNCS, "\nlocs {\n  @0 = unknown\n}\n"
    )
    var dir = fresh_dir("byvalue-cc")
    var assembly = String(dir, "/module.s")
    write_file(assembly, compiled(parse_ok(text)).module)
    var source = String(dir, "/host.c")
    write_file(source, HOST)
    var host = String(dir, "/host")
    var linked = run("gcc", ["-fPIE", "-pie", "-o", host, assembly, source])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, String(observed.stdout, observed.stderr))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
