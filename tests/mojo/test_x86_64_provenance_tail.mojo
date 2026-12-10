"""A scripted test build carries pointer identity and stack lifetimes across
proper tail calls (#54): the caller's call packet is handed to its callee,
and the caller's stack objects retire before the callee runs."""

from std.testing import TestSuite, assert_equal

from monk_x86_64.build import build
from monk_x86_64.files import write_file
from monk_x86_64.tools import run as run_tool

from common import parse_ok
from x86_64_run import fresh_dir, run, why


# @pick's indirect tail call and @hop's direct one move the pointer from the
# first parameter to @leaf's second; @hop's alloca dies at its tail call.
comptime HOPS = """global @base() size(8) align(8) zeros(8) {
}
extern @see(%p: ptr) -> i64 {
}
func @leaf(%x: i64, %p: ptr) -> ptr {
^entry:
  %w: i64 = call @see %p @0
  ret %p @0
}
func @hop(%p: ptr) -> ptr {
^entry:
  %slot: ptr = alloca stack i64 @0
  %x: i64 = const 5 @0
  tail_call @leaf %x, %p @0
}
func @pick(%p: ptr) -> ptr {
^entry:
  %f: ptr = funcaddr @hop @0
  tail_call_indirect params(ptr) %f, %p @0
}
func @start() -> i64 {
^entry:
  %base: ptr = globaladdr @base @0
  %r: ptr = call @pick %base @0
  %w: i64 = call @see %r @0
  ret %w @0
}
locs {
  @0 = unknown
}
"""

# A model of the packet stack that logs each routine; the end observer
# prints the log, so a missing, extra or misplaced packet shows in it.
comptime TRACKING = """#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static char log_[512];
static uint64_t args[8][4], results[8][4];
static unsigned depth;
static uintptr_t base;
static void note(const char *s) { strcat(log_, s); strcat(log_, " "); }
static void noted(char k, unsigned i, uint64_t t) {
    char s[32]; snprintf(s, sizeof s, "%c%u=%llu", k, i, (unsigned long long)t);
    note(s);
}
uint64_t __monk_prov_item(unsigned m, unsigned k, unsigned i, uintptr_t bits) {
    assert(!m && bits);
    if (k == 1) { assert(!i); base = bits; note("I1"); return 1; }
    assert(k == 0 && i == 1); note("I2"); return 2;
}
uint64_t __monk_prov_stack(uintptr_t f, unsigned m, uintptr_t b, size_t n, size_t a) {
    assert(f && !m && b && n == 8 && a == 8); note("S"); return 3;
}
void __monk_world_leave(uintptr_t f) { assert(f); note("L"); }
void __monk_prov_begin(void) {
    assert(depth < 8); ++depth;
    memset(args[depth], 0, sizeof args[depth]);
    memset(results[depth], 0, sizeof results[depth]);
    note("b");
}
void __monk_prov_arg(unsigned i, uint64_t t) { args[depth][i] = t; noted('a', i, t); }
uint64_t __monk_prov_in(unsigned i, uintptr_t bits) {
    assert(bits == base); noted('i', i, args[depth][i]); return args[depth][i];
}
void __monk_prov_out(unsigned i, uint64_t t) { results[depth][i] = t; noted('o', i, t); }
uint64_t __monk_prov_result(unsigned i, uintptr_t bits) {
    assert(bits == base); noted('r', i, results[depth][i]); return results[depth][i];
}
void __monk_prov_end(void) { assert(depth); --depth; note("e"); }
uint64_t __monk_world_call_736565(uintptr_t bits) {
    return __monk_prov_in(0, bits);
}
void __monk_world_end(void) { fputs(log_, stderr); }
"""

comptime TRACKED_LOG = (
    "b I1 b a0=1 i0=1 I2 e b a0=1 L i0=1 S e b a1=1 L i1=1 b a0=1 i0=1 e"
    " o0=1 L r0=1 e b a0=1 i0=1 e L "
)

# Without provenance, only the stack objects' lifetimes reach the observer.
comptime LIFETIMES = """#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static char log_[128];
void __monk_world_stack(uintptr_t f, unsigned m, uintptr_t b, size_t n, size_t a) {
    assert(f && !m && b && n == 8 && a == 8); strcat(log_, "S ");
}
void __monk_world_leave(uintptr_t f) { assert(f); strcat(log_, "L "); }
uint64_t __monk_world_call_736565(uintptr_t bits) {
    assert(bits); strcat(log_, "x "); return 4;
}
void __monk_world_end(void) { fputs(log_, stderr); }
"""


def built_with(
    name: String, observer_c: String, tracked: Bool
) raises -> String:
    var m = parse_ok(HOPS)
    var dir = fresh_dir(name)
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(c_path, observer_c)
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    try:
        _ = build(m, exe, True, observer, tracked)
    except err:
        raise Error(why(err))
    return exe


def test_a_tail_call_hands_its_packet_to_the_callee() raises:
    var exe = built_with("provenance-tail", TRACKING, True)
    var ran = run(exe, ["@start"])
    assert_equal(ran.stderr, TRACKED_LOG)
    assert_equal(ran.status, 0)
    assert_equal(ran.stdout, '{"values":["1"]}\n')


def test_a_tail_call_retires_the_callers_stack_objects() raises:
    var exe = built_with("observed-tail", LIFETIMES, False)
    var ran = run(exe, ["@start"])
    assert_equal(ran.stderr, "L S L x L x L ")
    assert_equal(ran.status, 0)
    assert_equal(ran.stdout, '{"values":["4"]}\n')


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
