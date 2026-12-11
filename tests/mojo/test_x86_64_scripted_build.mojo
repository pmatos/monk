"""The native harness links a separate observer and isolates its libc calls."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.build import build, build_program
from monk_x86_64.elf import undefined_symbols
from monk_x86_64.files import read_file, write_file
from monk_x86_64.program import compile
from monk_x86_64.tools import run as run_tool

from common import parse_ok
from x86_64_run import fresh_dir, holds, run, why


comptime CALL = """extern @malloc(%n: i64) -> i64 {
}
func @own(%x: i64) -> i64 {
^entry:
  %r: i64 = call @malloc %x @0
  ret %r @0
}
func export @test(%x: i64) -> i64 {
^entry:
  %z: i64 = call @own %x @0
  ret %z @0
}
locs {
  @0 = unknown
}
"""

comptime OBSERVER = """#include <stdlib.h>
unsigned long __monk_world_call_6d616c6c6f63(unsigned long x) {
    unsigned char *p = malloc(16);
    if (!p) return 0;
    p[0] = x + 1;
    unsigned long result = p[0];
    free(p);
    return result;
}
"""


def test_scripted_external_calls_and_the_module_object() raises:
    var m = parse_ok(CALL)
    var ordinary = compile(m)
    assert_true("\tcall\tmalloc\n" in ordinary.module)
    assert_false("__monk_world_call_" in ordinary.module)

    var dir = fresh_dir("scripted-build")
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(c_path, OBSERVER)
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    var program = compile(m, True, True)
    assert_true(".local\town\n" in program.module)
    assert_true(".globl\ttest\n" in program.module)
    assert_true("__funk_cli_target_0, own" in program.entry_bindings)
    assert_false("__funk_cli_target_1" in program.entry_bindings)
    assert_true("\tcall\town\n" in program.module)
    assert_true("\tcall\t__monk_world_call_6d616c6c6f63\n" in program.module)
    try:
        _ = build_program(program, exe, observer)
    except err:
        raise Error(why(err))
    var obj = String(exe, ".o")
    var data = read_file(obj)
    # Besides the routed call, the module names only the observer's weak
    # frame hook and the GOT through which it is loaded.
    var undefined = undefined_symbols(data)
    assert_true("__monk_world_call_6d616c6c6f63" in undefined)
    for name in undefined:
        assert_true(
            name
            in [
                "__monk_world_call_6d616c6c6f63",
                "__monk_world_leave",
                "_GLOBAL_OFFSET_TABLE_",
            ],
            name,
        )
    assert_false(holds(obj, "free"))
    assert_false(holds(obj, "__funk_cli_target_"))
    var ran = run(exe, ["--memory", "@test", "41"])
    assert_equal(ran.status, 0)
    assert_equal(ran.stderr, "")
    assert_equal(ran.stdout, '{"values":["42"],"memory":[]}\n')
    var private = run(exe, ["@own", "9"])
    assert_equal(private.status, 0)
    assert_equal(private.stdout, '{"values":["10"]}\n')


def test_variadic_sites_distinguish_the_types_after_the_fixed_prefix() raises:
    var m = parse_ok(
        """extern @dispatch(%tag: i64, ...) -> i64 {
}
func @test(%tag: i64, %p: ptr, %x: f64, %n: i32) -> i64 {
^entry:
  %r: i64 = call @dispatch %tag @0
  %s: i64 = call @dispatch %r, %p, %x @0
  %t: i64 = call @dispatch %s, %n @0
  ret %t @0
}
locs {
  @0 = unknown
}
"""
    )
    var program = compile(m, True)
    var labels: List[String] = [
        "__monk_world_call_6469737061746368_v",
        "__monk_world_call_6469737061746368_v7074722c663634",
        "__monk_world_call_6469737061746368_v693332",
    ]
    for label in labels:
        assert_true(String("\tcall\t", label, "\n") in program.module, label)


def test_observer_sees_returns_after_results_have_been_saved() raises:
    var m = parse_ok(
        """func @void() {
^entry:
  ret @0
}
func @mixed(%x: i64, %y: f64) -> i64, f64 {
^entry:
  ret %x, %y @0
}
locs {
  @0 = unknown
}
"""
    )
    var dir = fresh_dir("scripted-end")
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(
        c_path,
        """#include <unistd.h>
void __monk_world_end(void) {
    (void)write(2, "end\\n", 4);
    __asm__ volatile ("xor %%eax, %%eax; xor %%edx, %%edx; pxor %%xmm0, %%xmm0"
                      ::: "rax", "rdx", "xmm0");
}
""",
    )
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    assert_false("__monk_world_end" in compile(m).entry)
    assert_false("__monk_world_end" in compile(m, True).entry)
    try:
        _ = build(m, exe, True, observer)
    except err:
        raise Error(why(err))
    var mixed = run(exe, ["--memory", "@mixed", "42", "4607182418800017408"])
    assert_equal(mixed.status, 0)
    assert_equal(
        mixed.stdout, '{"values":["42","4607182418800017408"],"memory":[]}\n'
    )
    assert_equal(mixed.stderr, "end\n")
    var empty = run(exe, ["--memory", "@void"])
    assert_equal(empty.status, 0)
    assert_equal(empty.stdout, '{"values":[],"memory":[]}\n')
    assert_equal(empty.stderr, "end\n")


comptime ADDRESSES = """extern @count(%x: i8 sext) -> i64 {
}
extern @vsum(%n: i32, ...) -> i64 {
}
extern @twice(%x: i64) -> i64 {
}
func export @test(%x: i64) -> i64 {
^entry:
  %c: ptr = funcaddr @count @0
  %b: i8 = const 5 @0
  %u: i64 = call_indirect params(i8) results(i64) %c, %b @0
  %v: ptr = funcaddr @vsum @0
  %n: i32 = const 2 @0
  %w: i64 = call_indirect params(i32, i64) results(i64) %v, %n, %u @0
  %t: ptr = funcaddr @twice @0
  %r: i64 = call_indirect params(i64) results(i64) %t, %w @0
  ret %r @0
}
locs {
  @0 = unknown
}
"""

comptime ADDRESS_OBSERVER = """#include <stdlib.h>
static long counted;
long __monk_world_call_636f756e74(signed char x) { counted++; return x * 10; }
long __monk_world_call_7673756d_v693634(int n, long x) {
    return counted * 1000 + n * 100 + x;
}
void __monk_world_addr_7673756d(void) { abort(); }
long __monk_world_call_7477696365(long x) { return 2 * x + 1; }
"""


def test_calls_through_declaration_addresses_reach_the_stubs() raises:
    var m = parse_ok(ADDRESSES)
    var dir = fresh_dir("scripted-addresses")
    var c_path = String(dir, "/observer.c")
    var observer = String(dir, "/observer.o")
    var exe = String(dir, "/run")
    write_file(c_path, ADDRESS_OBSERVER)
    run_tool(
        "gcc", ["gcc", "-O0", "-c", c_path, "-o", observer], String(dir, "/gcc")
    )
    try:
        _ = build(m, exe, True, observer)
    except err:
        raise Error(why(err))
    var undefined = undefined_symbols(read_file(String(exe, ".o")))
    var hosts: List[String] = ["count", "vsum", "twice"]
    for host in hosts:
        assert_false(host in undefined, host)
    # The marked @count runs once, through its stub; @vsum through the stub
    # of its site's extra i64, never its canonical address; @twice through
    # the address that the pointer holds.
    var ran = run(exe, ["@test", "4"])
    assert_equal(ran.stderr, "")
    assert_equal(ran.status, 0)
    assert_equal(ran.stdout, '{"values":["2501"]}\n')


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
