"""Aggregates that a call passes by value to a variadic C function, built
by gcc (#53's stage 7b, `docs/decisions/x86-64-backend-abi.md#aggregates`):
a call marks an extra operand `byval(i, @L)`, and the C function reads it
with `va_arg` as a structure, in registers, with SSE eightbytes that `%al`
counts, and in memory, beside a scalar extra and with an `sret` result.
Each call's `%al` counts its SSE registers, which the code checks too,
since what `%rax` held before may hide a missing count from `va_arg`.

monk_ir's verifier rejects such a marker until #53's stage 7b-2 gives it its
meaning, so the module is parsed without validation; the backend's own
checks still run.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.files import write_file
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_byvalue_common import LAYOUTS
from x86_64_common import compiled, shown
from x86_64_run import fresh_dir, run

comptime EXTERNS = """extern @va_sum(%n: i32, ...) -> i64 {
}

extern @va_make(%n: i32, ...) -> ptr sret(@mix) {
}

"""
"""The variadic C functions that the module calls."""

comptime FUNCS = """func @mix_at(%p: ptr, %a: i32) -> ptr {
^e:
  store nonatomic %a, %p @0
  %four: i64 = const 4 @0
  %q: ptr = ptradd %p, %four @0
  %b: f32 = const 2.5 @0
  store nonatomic %b, %q @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %p, %eight @0
  %c: f64 = const 300.0 @0
  store nonatomic %c, %w @0
  ret %p @0
}

func export @m_va(%x: i64) -> i64 {
^e:
  %m: ptr = alloca stack i64 2 @0
  %one: i32 = const 1 @0
  %m1: ptr = call @mix_at %m, %one @0
  %b: ptr = alloca stack i64 5 @0
  %five: i64 = const 5 @0
  %u: i64 = call @fill %b, %five, %x @0
  %n: i32 = const 3 @0
  %d: f64 = const 0.25 @0
  %r: i64 = call @va_sum byval(1, @mix) byval(3, @big) %n, %m, %d, %b @0
  ret %r @0
}

func export @m_va_make(%a: i32) -> f64 {
^e:
  %m: ptr = alloca stack i64 2 @0
  %m1: ptr = call @mix_at %m, %a @0
  %n: i32 = const 1 @0
  %r: ptr = call @va_make byval(1, @mix) %n, %m @0
  %eight: i64 = const 8 @0
  %w: ptr = ptradd %r, %eight @0
  %c: f64 = load nonatomic %w @0
  ret %c @0
}

func @fill(%s: ptr, %n: i64, %x: i64) -> i64 {
^e:
  %z: i64 = const 0 @0
  br ^l(%z) @0
^l(%i: i64):
  %e: i64 = const 8 @0
  %off: i64 = mul %i, %e @0
  %q: ptr = ptradd %s, %off @0
  %ten: i64 = const 10 @0
  %t: i64 = mul %i, %ten @0
  %v: i64 = add %x, %t @0
  store nonatomic %v, %q @0
  %one: i64 = const 1 @0
  %j: i64 = add %i, %one @0
  %more: i1 = icmp slt %j, %n @0
  cond_br %more, ^l(%j), ^d @0
^d:
  ret %z @0
}
"""
"""The monk functions that the C host calls."""

comptime HOST = """#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>

struct mix { int32_t a; float b; double c; };
struct big { int64_t w[5]; };

/* A mix, a double and a big, by value after the count. */
int64_t va_sum(int32_t n, ...) {
    va_list ap;
    va_start(ap, n);
    struct mix m = va_arg(ap, struct mix);
    double d = va_arg(ap, double);
    struct big b = va_arg(ap, struct big);
    va_end(ap);
    int64_t t = n + m.a * 1000 + (int64_t)(m.b * 10) + (int64_t)m.c;
    t += (int64_t)(d * 4);
    for (int i = 0; i < 5; i++) t += b.w[i];
    return t;
}
/* A mix that comes back with its floats doubled. */
struct mix va_make(int32_t n, ...) {
    va_list ap;
    va_start(ap, n);
    struct mix m = va_arg(ap, struct mix);
    va_end(ap);
    return (struct mix){ m.a + n, m.b * 2, m.c * 2 };
}

int64_t m_va(int64_t);
double m_va_make(int32_t);

#define CHECK(c) do { if (!(c)) { printf("failed: %s\\n", #c); return 1; } } while (0)

int main(void) {
    /* 3 + (1000 + 25 + 300) + 1 + (5 + 15 + 25 + 35 + 45). */
    CHECK(m_va(5) == 1454);
    CHECK(m_va_make(2) == 600.0);
    return 0;
}
"""
"""The C side: the variadic functions, and a main that calls the module."""


def module_text() -> String:
    return String(LAYOUTS, EXTERNS, FUNCS, "\nlocs {\n  @0 = unknown\n}\n")


def test_gcc_reads_marked_extra_operands_with_va_arg() raises:
    var dir = fresh_dir("byvalue-va")
    var assembly = String(dir, "/module.s")
    var code = compiled(parse_ok(module_text())).module.copy()
    # The mix's and the double's SSE eightbytes, and the mix's alone.
    assert_true("\tmovl\t$2, %eax\n\tcall\tva_sum\n" in code, code)
    assert_true("\tmovl\t$1, %eax\n\tcall\tva_make\n" in code, code)
    write_file(assembly, code)
    var source = String(dir, "/host.c")
    write_file(source, HOST)
    var host = String(dir, "/host")
    var linked = run("gcc", ["-fPIE", "-pie", "-o", host, assembly, source])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, String(observed.stdout, observed.stderr))


comptime STUB = (
    "__monk_world_call_76615f73756d_v70747220627976616c28406d6978292c6636342c"
    "70747220627976616c284062696729"
)
"""The world stub of `@m_va`'s call, whose extra types are
`ptr byval(@mix),f64,ptr byval(@big)`, as
`scripts/harness/test_world_aggregates.py` names it too."""


def test_a_scripted_build_calls_the_stub_of_the_marked_types() raises:
    var m = parse_ok(module_text())
    var code: String
    try:
        code = compile(m, True, False, True).module.copy()
    except ds:
        raise Error(shown(ds))
    assert_true(String("call\t", STUB, "\n") in code, code)


def refused(call: String) raises -> String:
    """The diagnostics of compiling a function that makes the call `call`
    to the declarations above, which must not compile."""
    var text = String(
        LAYOUTS,
        EXTERNS,
        "extern @fixed(%p: ptr) -> i64 {\n}\n\n",
        "func @f(%n: i32, %p: ptr) -> i64 {\n^e:\n  ",
        call,
        "\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
    )
    var m = parse_ok(text)
    try:
        _ = compile(m, False, False, False)
    except ds:
        return shown(ds)
    raise Error(String("compiled a call it must reject: ", call))


def test_a_marker_on_a_fixed_operand_is_refused() raises:
    var said = refused("%r: i64 = call @va_sum byval(0, @mix) %n, %p @0")
    assert_true("not an extra operand" in said, said)


def test_a_marker_on_a_call_to_a_fixed_declaration_is_refused() raises:
    var said = refused("%r: i64 = call @fixed byval(0, @mix) %p @0")
    assert_true("not an extra operand" in said, said)


def test_a_marker_that_names_no_layout_is_refused() raises:
    var said = refused("%r: i64 = call @va_sum byval(1, @nothing) %n, %p @0")
    assert_true("no layout @nothing" in said, said)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
