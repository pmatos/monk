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


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
