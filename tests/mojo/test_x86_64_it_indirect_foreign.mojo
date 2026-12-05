"""Calls through the addresses of external declarations (#48): each picked
declaration gets its own System V extensions and vector count, and a
declaration's address is the one C sees."""

from std.testing import TestSuite, assert_equal

from monk_x86_64.files import write_file
from common import parse_ok
from x86_64_common import compiled
from x86_64_run import built, fresh_dir, run


comptime MARKED = """extern @signedArg(%x: i8 sext) -> i32 {
}

extern @unsignedArg(%x: i8 zext) -> i32 {
}

extern @unlinkedCandidate(%x: i8 sext) -> i32 {
}

func export @dispatch(%p: ptr, %x: i8) -> i32 {
^e:
  %r: i32 = call_indirect params(i8) results(i32) %p, %x @0
  ret %r @0
}

func export @cAddress() -> ptr {
^e:
  %p: ptr = funcaddr @signedArg @0
  ret %p @0
}

locs {
  @0 = unknown
}
"""

comptime MARKED_HOST = """#include <stdio.h>
typedef int (*Target)(int);
extern int dispatch(Target, int);
extern Target cAddress(void);
int signedArg(int x) { return x; }
int unsignedArg(int x) { return x; }
int main(void) {
    int s = dispatch(signedArg, 0x5a5a0080);
    int u = dispatch(unsignedArg, 0x5a5a0080);
    int same = cAddress() == signedArg;
    printf("sign-extended %d, zero-extended %d, same address %d\\n", s, u, same);
    return !(s == -128 && u == 128 && same);
}
"""

comptime ABS = """extern @abs(%x: i32) -> i32 {
}

func @dispatch(%x: i32) -> i32 {
^e:
  %p: ptr = funcaddr @abs @0
  %r: i32 = call_indirect params(i32) results(i32) %p, %x @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""

comptime PRINTF = """global @fmt() size(6) align(1) const units(37, 46, 49, 102, 10, 0) {
}

extern @printf(%fmt: ptr, ...) -> i32 {
}

func @emit(%v: f64) -> i32 {
^e:
  %fmt: ptr = globaladdr @fmt @0
  %callee: ptr = funcaddr @printf @0
  %r: i32 = call_indirect params(ptr, f64) results(i32) %callee, %fmt, %v @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""


def test_the_picked_declaration_selects_its_extension_and_c_sees_its_address() raises:
    var dir = fresh_dir("indirect-marked-imports")
    var assembly = String(dir, "/module.s")
    var source = String(dir, "/host.c")
    var host = String(dir, "/host")
    write_file(assembly, compiled(parse_ok(MARKED)).module)
    write_file(source, MARKED_HOST)
    var linked = run("gcc", ["-fPIE", "-pie", "-o", host, assembly, source])
    assert_equal(linked.status, 0, linked.stderr)
    var observed = run(host, [])
    assert_equal(observed.status, 0, observed.stderr)
    assert_equal(
        observed.stdout,
        "sign-extended -128, zero-extended 128, same address 1\n",
    )


def test_a_call_through_an_imported_address_reaches_libc() raises:
    var exe = String(fresh_dir("indirect-import-abs"), "/program")
    _ = built(parse_ok(ABS), exe)
    var observed = run(exe, ["@dispatch", "-42"])
    assert_equal(observed.status, 0, observed.stderr)
    assert_equal(observed.stdout, '{"values":["42"]}\n')


def test_a_variadic_import_through_its_address_gets_the_vector_count() raises:
    var exe = String(fresh_dir("indirect-import-printf"), "/program")
    _ = built(parse_ok(PRINTF), exe)
    var observed = run(exe, ["@emit", "4609434218613702656"])
    assert_equal(observed.status, 0, observed.stderr)
    assert_equal(observed.stdout, '1.5\n{"values":["4"]}\n')


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
