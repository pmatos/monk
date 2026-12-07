"""Addresses of external declarations in globals' initializers as native
code (the human's ruling of 2026-12-05 on #182): an `addr` piece names the
declaration's C symbol, so it holds the address that `funcaddr` gives,
and a call through it reaches libc. A scripted test build names the
declaration's stub instead, as `funcaddr` does there (#178)."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.lower import module as lower
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_common import compiled, shown
from x86_64_run import built, fresh_dir, run

comptime TABLE = """extern @abs(%x: i32) -> i32 {
}

extern @printf(%fmt: ptr, ...) -> i32 {
}

global @table() size(24) align(8) const addr(@abs) addr(@printf) addr(@abs, 3) {
}

global @fmt() size(6) align(1) const units(37, 46, 49, 102, 10, 0) {
}

func @entry(%i: i64) -> ptr {
^e:
  %t: ptr = globaladdr @table @0
  %k: i64 = const 8 @0
  %o: i64 = mul %i, %k @0
  %s: ptr = ptradd %t, %o @0
  %p: ptr = load nonatomic %s @0
  ret %p @0
}

func @distances() -> i64, i64, i64 {
^e:
  %zero: i64 = const 0 @0
  %one: i64 = const 1 @0
  %two: i64 = const 2 @0
  %a: ptr = call @entry %zero @0
  %p: ptr = call @entry %one @0
  %b: ptr = call @entry %two @0
  %fa: ptr = funcaddr @abs @0
  %fp: ptr = funcaddr @printf @0
  %xa: i64 = ptr_expose %a @0
  %xp: i64 = ptr_expose %p @0
  %xb: i64 = ptr_expose %b @0
  %ya: i64 = ptr_expose %fa @0
  %yp: i64 = ptr_expose %fp @0
  %da: i64 = sub %xa, %ya @0
  %dp: i64 = sub %xp, %yp @0
  %db: i64 = sub %xb, %xa @0
  ret %da, %dp, %db @0
}

func @dispatch(%x: i32) -> i32 {
^e:
  %zero: i64 = const 0 @0
  %p: ptr = call @entry %zero @0
  %r: i32 = call_indirect params(i32) results(i32) %p, %x @0
  ret %r @0
}

func @emit(%v: f64) -> i32 {
^e:
  %one: i64 = const 1 @0
  %p: ptr = call @entry %one @0
  %fmt: ptr = globaladdr @fmt @0
  %r: i32 = call_indirect params(ptr, f64) results(i32) %p, %fmt, %v @0
  ret %r @0
}

locs {
  @0 = unknown
}
"""


def lowering_errors(m: Module, scripted: Bool) raises -> List[Diagnostic]:
    """The diagnostics that lowering `m` raises, or fails the test if it
    lowers `m`."""
    var ds = List[Diagnostic]()
    var lowered = False
    try:
        _ = lower.module(m, scripted=scripted)
        lowered = True
    except e:
        ds = e^
    assert_false(lowered, "the backend lowered a module it must report")
    return ds^


def test_an_initializer_names_a_declaration_by_its_c_symbol() raises:
    var program = compiled(parse_ok(TABLE))
    var asm = program.module
    # The entry object's anchors give the declarations canonical addresses.
    assert_true("\t.quad\tabs\n" in program.entry, program.entry)
    assert_true("\t.quad\tprintf\n" in program.entry, program.entry)
    assert_true("\t.quad\tabs+0\n" in asm, asm)
    assert_true("\t.quad\tprintf+0\n" in asm, asm)
    assert_true("\t.quad\tabs+3\n" in asm, asm)


def test_an_initializer_holds_the_address_funcaddr_gives() raises:
    var exe = String(fresh_dir("init-extern-distances"), "/program")
    _ = built(parse_ok(TABLE), exe)
    var observed = run(exe, ["@distances"])
    assert_equal(observed.status, 0, observed.stderr)
    assert_equal(observed.stdout, '{"values":["0","0","3"]}\n')


def test_a_call_through_an_initializer_s_address_reaches_libc() raises:
    var exe = String(fresh_dir("init-extern-calls"), "/program")
    _ = built(parse_ok(TABLE), exe)
    var abs = run(exe, ["@dispatch", "-42"])
    assert_equal(abs.status, 0, abs.stderr)
    assert_equal(abs.stdout, '{"values":["42"]}\n')
    var printf = run(exe, ["@emit", "4609434218613702656"])
    assert_equal(printf.status, 0, printf.stderr)
    assert_equal(printf.stdout, '1.5\n{"values":["4"]}\n')


def test_a_scripted_build_names_a_declaration_s_stub() raises:
    var m = parse_ok(
        'extern @abs(%x: i32) -> i32 {\n}\n\nextern @"a b"() {\n}\n\n'
        "extern @vsum(%n: i32, ...) -> i64 {\n}\n\n"
        'global @held() size(24) align(8) addr(@abs) addr(@"a b", 2)'
        " addr(@vsum) {\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    var program = compile(m, scripted=True)
    var quads: List[String] = [
        "__monk_world_call_616273+0",
        "__monk_world_call_612062+2",
        "__monk_world_addr_7673756d+0",
    ]
    for q in quads:
        assert_true(String("\t.quad\t", q, "\n") in program.module, q)
    var anchors: List[String] = [
        "__monk_world_call_616273",
        "__monk_world_call_612062",
        "__monk_world_addr_7673756d",
    ]
    for a in anchors:
        assert_true(String("\t.quad\t", a, "\n") in program.entry, a)
    assert_false("\t.quad\tabs" in program.module)


def test_a_declaration_no_c_symbol_spells_is_reported_at_the_global() raises:
    var m = parse_ok(
        'extern @"a b"() {\n}\n\nglobal @held() size(8) align(8)'
        ' addr(@"a b") {\n}\n\nlocs {\n  @0 = unknown\n}\n'
    )
    var ds = lowering_errors(m, False)
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].func == String("held"), shown(ds))
    assert_equal(
        ds[0].message,
        (
            'the backend cannot name the C symbol of external declaration @"a'
            ' b": it is not a word, or it starts with __funk'
        ),
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
