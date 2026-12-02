"""Memory run natively (pmatos/funk#231): `alloca`, `load`, `store` and `ptradd` in
the default memory, and in another memory of bytes
(`docs/decisions/x86-64-backend-lowering-memory.md`). A value stored and
loaded back is itself at every width, an `i1` reads back as a byte of 0
or 1, a narrower load reads the low bytes, each pass of a loop allocates
anew, and an allocation larger than its stack reports that it ran out. The
port of funk's `crates/funk/tests/memory.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.width import PAIR, one_register

from monk_common import boundaries, build, expect, module, spell, try_build
from monk_common_a import fill
from monk_run import Ran, run_sh


def round_trip(w: UInt32) -> String:
    """`@round_W(%v: iW) -> iW`: stores `%v` in an allocation of its own
    and loads it back."""
    return fill(
        """func @round_{w}(%v: i{w}) -> i{w} {
^entry:
  %p: ptr = alloca stack i{w} @0
  store nonatomic %v, %p @0
  %r: i{w} = load nonatomic %p @0
  ret %r @0
}
""",
        ["w"],
        [String(w)],
    )


def shapes() -> List[String]:
    """Functions on bytes, pointers and loops."""
    var funcs = List[String]()
    for w in one_register():
        funcs.append(round_trip(w))
    funcs.append(round_trip(PAIR))
    funcs.append(
        """func @padding(%v: i1) -> i8 {
^entry:
  %p: ptr = alloca stack i8 @0
  store nonatomic %v, %p @0
  %r: i8 = load nonatomic %p @0
  ret %r @0
}
"""
    )
    funcs.append(
        """func @narrower(%v: i32) -> i16, i8 {
^entry:
  %p: ptr = alloca stack i32 @0
  store nonatomic %v, %p @0
  %lo: i16 = load nonatomic %p @0
  %one: i1 = const true @0
  %two: i64 = const 2 @0
  %q: ptr = ptradd %p, %two @0
  %r: ptr = ptradd %q, %one @0
  %b: i8 = load nonatomic %r @0
  ret %lo, %b @0
}
"""
    )
    funcs.append(
        """func @through(%v: i64) -> i64 {
^entry:
  %p: ptr = alloca stack i64 @0
  %s: ptr = alloca stack ptr align(64) @0
  store nonatomic %v, %p @0
  store nonatomic %p, %s @0
  %q: ptr = load nonatomic %s @0
  %r: i64 = load nonatomic %q @0
  ret %r @0
}
"""
    )
    # Each pass stores its count in a new allocation and keeps the first
    # one, which still holds 0 after the last pass.
    funcs.append(
        """func @passes(%n: i32) -> i32, i32 {
^entry:
  %z: i32 = const 0 @0
  %p0: ptr = alloca stack i32 @0
  store nonatomic %z, %p0 @0
  br ^head(%z, %p0) @0
^head(%i: i32, %last: ptr):
  %done: i1 = icmp sge %i, %n @0
  cond_br %done, ^exit, ^body @0
^body:
  %one: i32 = const 1 @0
  %j: i32 = add %i, %one @0
  %q: ptr = alloca stack i32 @0
  store nonatomic %j, %q @0
  br ^head(%j, %q) @0
^exit:
  %first: i32 = load nonatomic %p0 @0
  %end: i32 = load nonatomic %last @0
  ret %first, %end @0
}
"""
    )
    # `%k` KiB on each of `%n` passes.
    funcs.append(
        """func @grow(%n: i32) -> i32 {
^entry:
  %z: i32 = const 0 @0
  br ^head(%z) @0
^head(%i: i32):
  %done: i1 = icmp sge %i, %n @0
  cond_br %done, ^exit, ^body @0
^body:
  %p: ptr = alloca stack i8 65536 @0
  %one: i32 = const 1 @0
  %j: i32 = add %i, %one @0
  store nonatomic %j, %p @0
  br ^head(%j) @0
^exit:
  ret %i @0
}
"""
    )
    funcs.append(
        """func @big() -> i8 {
^entry:
  %p: ptr = alloca stack i8 1048576 align(8388608) @0
  %c: i8 = const 7 @0
  %k: i64 = const 1048575 @0
  %q: ptr = ptradd %p, %k @0
  store nonatomic %c, %q @0
  %r: i8 = load nonatomic %q @0
  ret %r @0
}
"""
    )
    return funcs^


def test_a_value_stored_and_loaded_back_is_itself_at_every_width() raises:
    var exe = build("memory-round", module(shapes()))
    for w in one_register():
        for v in boundaries(w):
            var s = spell(w, v)
            expect(exe, [String("@round_", w), s], [s])
    var wide: List[Int128] = [
        0,
        1,
        -1,
        Int128.min,
        Int128.max,
        Int128(1) << 64,
    ]
    for v in wide:
        var s = String(v)
        expect(exe, ["@round_128", s], [s])
    expect(exe, ["@padding", "true"], ["1"])
    expect(exe, ["@padding", "false"], ["0"])
    expect(exe, ["@narrower", "67305985"], ["513", "2"])
    expect(exe, ["@through", "-5"], ["-5"])
    expect(exe, ["@big"], ["7"])


def test_each_pass_of_a_loop_allocates_anew() raises:
    var exe = build("memory-passes", module(shapes()))
    expect(exe, ["@passes", "0"], ["0", "0"])
    expect(exe, ["@passes", "5"], ["0", "5"])


def run_small(exe: String, args: List[String]) raises -> Ran:
    """Runs `exe` with `args` under a stack limit of 1 MiB and an address
    space of 1 GiB, set for its own process by `sh`."""
    var argv: List[String] = [exe]
    argv.extend(args.copy())
    return run_sh('ulimit -s 1024 && ulimit -v 1048576 && exec "$@"', argv)


def test_a_loop_that_outgrows_its_stack_says_so() raises:
    """A loop that allocates is unbounded, as a recursion is: it gets the
    process's stack limit, and says so when it outgrows it."""
    var exe = build("memory-grow", module(shapes()))
    var ran = run_small(exe, ["@grow", "8"])
    assert_equal(ran.stdout, '{"values":["8"]}\n', ran.stderr)
    ran = run_small(exe, ["@grow", "64"])
    var program = exe
    assert_equal(ran.status, 2, String(ran.stdout, ran.stderr))
    assert_equal(ran.stdout, "")
    assert_equal(
        ran.stderr,
        String(
            program,
            ": @grow ran out of the 1048576 bytes of stack reserved for it\n",
        ),
    )


def test_a_memory_of_bytes_runs_and_another_is_reported() raises:
    """A memory other than 0 whose units are bytes and pointers 64 bits
    runs as memory 0 does; one of other units is reported where its pointer
    is defined."""
    var one = """func @one(%v: i16) -> i16 {
^entry:
  %p: ptr(1) = alloca stack i16 @0
  %s: ptr = alloca stack ptr(1) @0
  store nonatomic %v, %p @0
  store nonatomic %p, %s @0
  %q: ptr(1) = load nonatomic %s @0
  %r: i16 = load nonatomic %q @0
  ret %r @0
}
"""
    var bytes = String(
        "layout memory(1, unit(8), pointer(64), little, align(16))\n\n",
        module([one]),
    )
    var exe = build("memory-one", bytes)
    expect(exe, ["@one", "-300"], ["-300"])
    var wide = bytes.replace("unit(8)", "unit(16)")
    var built = try_build("memory-wide", wide, List[String]())
    var ran = built[0].copy()
    assert_equal(ran.status, 1, String(ran.stdout, ran.stderr))
    var report = String(ran.stdout, ran.stderr)
    assert_true(
        "memory 1 of 16-bit units and 64-bit little pointers" in report,
        report,
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
