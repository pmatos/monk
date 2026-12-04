"""A scripted test build carries pointer identity through real SSA and ABI
moves when it tracks provenance, and an ordinary build carries none."""

from std.testing import TestSuite, assert_equal, assert_false

from monk_x86_64.build import build
from monk_x86_64.files import write_file
from monk_x86_64.program import compile
from monk_x86_64.tools import run as run_tool

from common import parse_ok
from x86_64_run import fresh_dir, run, why


comptime CHOOSE = """global @base() size(8) align(8) zeros(8) {
}
extern @see(%p: ptr) -> i64 {
}
func @identity(%p: ptr) -> ptr {
^entry:
  ret %p @0
}
func @choose(%wide: i1) -> i64 {
^entry:
  %base: ptr = globaladdr @base @0
  %distance: i128 = const 18446744073709551616 @0
  %far: ptr = ptradd %base, %distance @0
  %stop: i1 = const false @0
  br ^rotate(%base, %far, %wide) @0
^rotate(%left: ptr, %right: ptr, %swap: i1):
  cond_br %swap, ^rotate(%right, %left, %stop), ^send(%left) @0
^send(%p: ptr):
  %identity: ptr = funcaddr @identity @0
  %copy: ptr = call_indirect params(ptr) results(ptr) %identity, %p @0
  %witness: i64 = call @see %copy @0
  ret %witness @0
}
locs {
  @0 = unknown
}
"""

# The observer returns the witnessed argument identity as an ordinary integer.
# Both pointers really have the same bits at every call and return boundary.
comptime OBSERVER = """#include <assert.h>
#include <stdint.h>
struct delta { uint64_t lo, hi, fixed, stride; uint32_t width; };
static uintptr_t base;
static unsigned depth;
static uint64_t arg, result;
uint64_t __monk_prov_item(unsigned m, unsigned k, unsigned i, uintptr_t bits) {
    assert(!m && !i && bits);
    if (k == 1) { base = bits; return 1; }
    assert(k == 0 || k == 2);
    return 3;
}
uint64_t __monk_prov_add(uint64_t src, uintptr_t bits, const struct delta *d) {
    assert(src == 1 && bits == base && d->width == 128);
    assert(d->lo == 0 && d->hi == 1 && d->fixed == 0 && d->stride == 1);
    return 2;
}
void __monk_prov_begin(void) { ++depth; arg = result = 0; }
void __monk_prov_arg(unsigned i, uint64_t t) {
    assert(depth == 2 && i == 0 && (t == 1 || t == 2)); arg = t;
}
uint64_t __monk_prov_in(unsigned i, uintptr_t bits) {
    assert(depth == 2 && i == 0 && bits == base); return arg;
}
void __monk_prov_out(unsigned i, uint64_t t) {
    assert(depth == 2 && i == 0 && t == arg); result = t;
}
uint64_t __monk_prov_result(unsigned i, uintptr_t bits) {
    assert(depth == 2 && i == 0 && bits == base); return result;
}
void __monk_prov_end(void) { assert(depth); --depth; }
uint64_t __monk_world_call_736565(uintptr_t bits) {
    return __monk_prov_in(0, bits);
}
void __monk_world_end(void) { assert(depth == 1); }
"""


def test_wrapped_offsets_keep_their_identity_across_a_cyclic_phi_and_calls() raises:
    var m = parse_ok(CHOOSE)
    var ordinary = compile(m)
    assert_false("__monk_prov_" in ordinary.module)
    assert_false("__monk_prov_" in ordinary.entry)
    var legacy = compile(m, True, True)
    assert_false("__monk_prov_" in legacy.module)
    assert_false("__monk_prov_" in legacy.entry)

    var dir = fresh_dir("scripted-provenance")
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(c_path, OBSERVER)
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    try:
        _ = build(m, exe, True, observer, True)
    except err:
        raise Error(why(err))
    for cond, expected in [(String("false"), 1), (String("true"), 2)]:
        var ran = run(exe, ["@choose", cond])
        assert_equal(ran.status, 0)
        assert_equal(ran.stderr, "")
        assert_equal(ran.stdout, String('{"values":["', expected, '"]}\n'))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
