"""Frames of a page or more are probed, and a built executable runs each
function on a stack it reserves for it, so the process's stack limit does
not bound a frame (`docs/decisions/x86-64-backend.md#frames-and-slots`,
`docs/decisions/x86-64-backend-executable.md#running-one-function`). That
stack covers every call the function can make; a recursive function gets
the process's stack limit instead when that is more
(`docs/decisions/x86-64-backend-executable.md#the-runs-stack`). The port of
funk's `crates/funk-x86-64/tests/stack.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.types import int_type
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Block, Op
from monk_ir.ir.location import LocRef, Location
from monk_ir.ir.module import Func, Module
from monk_x86_64.files import write_file
from monk_x86_64.frame import size_for
from monk_run import Ran
from x86_64_common import compiled
from x86_64_run import built as built_outputs, fresh_dir, run, run_limited


def deep(mut m: Module, n: Int) -> Func:
    """`@deep(%x: i64) -> i64`, which adds 1 to `%x` `n` times, one value
    per add, so its frame holds about `n` slots of 8 bytes."""
    return chained(m, "deep", n, List[String]())


def chained(mut m: Module, name: String, n: Int, callees: List[String]) -> Func:
    """`@name(%x: i64) -> i64`, which adds 1 to `%x` `n` times, one value
    per add, then passes the sum through a call to each of `callees` in
    turn, and returns what the last one gives: `n + 2` values, and one more
    for each call."""
    var here = m.locs.push(Location.unknown())
    var i64 = int_type(64)
    var one = Op("const", here).attr(Attr.int(1)).result("one", i64.copy())
    var b = Block("entry").op(one^)
    var last = String("x")
    for k in range(n):
        var v = String("v", k)
        var add = (
            Op("add", here).operand(last).operand("one").result(v, i64.copy())
        )
        b = b^.op(add^)
        last = v^
    for k in range(len(callees)):
        var r = String("r", k)
        var call = (
            Op("call", here)
            .attr(Attr.sym(callees[k]))
            .operand(last)
            .result(r, i64.copy())
        )
        b = b^.op(call^)
        last = r^
    b = b^.op(Op("ret", here).operand(last))
    return Func(name).param("x", i64.copy()).result(i64^).block(b^)


def figure(need: Int) -> Int:
    """The stack that the table gives a function of one parameter, a run of
    which needs `need` bytes below its return address: the wrapper's
    return address, saved `%rbp` and frame of one slot, and 16 KiB for the
    runtime, rounded up to a page."""
    return (need + 16 + 16 + 16 * 1024 + 4095) // 4096 * 4096


def own(values: Int) raises -> Int:
    """The bytes of a function's frame of `values` values, and its return
    address and saved `%rbp`."""
    guard case .Some(size) = size_for(values) else:
        raise Error(String("no frame of ", values, " values"))
    return Int(size) + 16


def seven(mut m: Module) -> Func:
    """`@seven() -> i8`, with a frame of one slot."""
    var here = m.locs.push(Location.unknown())
    var i8 = int_type(8)
    return (
        Func("seven")
        .result(i8.copy())
        .block(
            Block("entry")
            .op(Op("const", here).attr(Attr.int(7)).result("c", i8^))
            .op(Op("ret", here).operand("c"))
        )
    )


def fresh(name: String) raises -> String:
    """A fresh, empty directory named after `name`."""
    return fresh_dir(String("stack-", name))


def built(name: String, m: Module) raises -> String:
    """Builds `m` into a fresh directory named after `name`."""
    var exe = String(fresh(name), "/", name)
    _ = built_outputs(m, exe)
    return exe^


def stack() -> List[String]:
    """An 8 MiB limit on the process's own stack."""
    return ["-s 8192"]


def data() -> List[String]:
    """A 1 MiB limit on the data a run maps, and 16 MiB more on its address
    space, which binds even on a kernel that ignores the limit on data."""
    return ["-d 1024", "-v 17408"]


def report(ran: Ran) -> String:
    """A run's exit status and what it wrote, as one string to compare."""
    return String(ran.status, "|", ran.stdout, "|", ran.stderr)


def printed(ran: Ran, value: String) raises:
    """Checks that `ran` exited with 0, printed `value` and wrote nothing
    to standard error."""
    assert_equal(
        report(ran), report(Ran(0, String('{"values":["', value, '"]}\n'), ""))
    )


def test_a_frame_well_over_8_mib_runs_under_an_8_mib_stack_limit() raises:
    var n = 10 << 17
    var m = Module()
    var f = deep(m, n)
    var exe = built("deep", m^.func(f^))
    var want = String(n + 5)
    printed(run(exe, ["@deep", "5"]), want)
    printed(run_limited(stack(), exe, ["@deep", "5"]), want)


def test_a_stack_that_cannot_be_reserved_is_reported_in_one_line() raises:
    var n = 200_000
    var m = Module()
    var d = deep(m, n)
    var s = seven(m)
    var exe = built("reserve", m^.func(d^).func(s^))
    printed(run_limited(data(), exe, ["@seven"]), "7")
    var out = run_limited(data(), exe, ["@deep", "5"])
    var err = out.stderr
    assert_equal(out.status, 2, err)
    assert_equal(out.stdout, "")
    assert_true(
        err.startswith(String(exe, ": cannot reserve "))
        and err.endswith(" bytes of stack for @deep\n")
        and err.count("\n") == 1,
        err,
    )
    printed(run(exe, ["@deep", "5"]), String(n + 5))


def add_op(here: LocRef, s: String, a: String, b: String) -> Op:
    """`%s: i64 = add %a, %b` at `here`."""
    return Op("add", here).operand(a).operand(b).result(s, int_type(64))


def test_many_parameters_probe_the_wrapper_and_the_function() raises:
    var n = 600
    var m = Module()
    var here = m.locs.push(Location.unknown())
    var i64 = int_type(64)
    var f = Func("many").result(i64.copy())
    for j in range(n):
        f = f^.param(String("a", j), i64.copy())
    f = f^.block(
        Block("entry")
        .op(add_op(here, "s", "a0", "a6"))
        .op(add_op(here, "t", "s", String("a", n - 1)))
        .op(Op("ret", here).operand("t"))
    )
    var exe = built("many", m^.func(f^))
    var argv: List[String] = ["@many"]
    for j in range(n):
        argv.append(String(j * 1000))
    var out = run_limited(stack(), exe, argv)
    printed(out, String((6 + n - 1) * 1000))


def cannot_reserve(ran: Ran, exe: String, bytes: Int, name: String) raises:
    """Checks that `ran` reports, in one line, that the stack of `bytes`
    bytes for `@name` cannot be reserved."""
    var want = Ran(
        2,
        "",
        String(
            exe, ": cannot reserve ", bytes, " bytes of stack for @", name, "\n"
        ),
    )
    assert_equal(report(ran), report(want))


def test_the_stack_of_a_run_covers_each_frame_of_a_chain_of_calls() raises:
    """`@top` calls `@mid`, which calls `@leaf`, each with a frame of more
    than a megabyte: far more than the 16 KiB of slack that a stack sized
    from `@top`'s frame alone had. The figure is the sum of the three, as
    the report of a stack that a limit of 1 MiB cannot hold shows."""
    var n = 150_000
    var m = Module()
    var top = chained(m, "top", n, ["mid"])
    var mid = chained(m, "mid", n, ["leaf"])
    var leaf = chained(m, "leaf", n, List[String]())
    var exe = built("chain", m^.func(top^).func(mid^).func(leaf^))
    printed(run(exe, ["@top", "5"]), String(3 * n + 5))
    printed(run_limited(stack(), exe, ["@top", "5"]), String(3 * n + 5))
    var leaf_need = own(n + 2)
    var mid_need = own(n + 3) + leaf_need
    var top_need = own(n + 3) + mid_need
    var names: List[String] = ["top", "mid", "leaf"]
    var needs: List[Int] = [top_need, mid_need, leaf_need]
    for i in range(len(names)):
        var out = run_limited(data(), exe, [String("@", names[i]), "5"])
        cannot_reserve(out, exe, figure(needs[i]), names[i])


def spiral(name: String, calls: List[String]) raises -> Tuple[String, Int]:
    """`@spiral` makes the calls `calls`, in order, to `@deep`, with its
    frame of more than a megabyte, and to itself, without end. Returns the
    executable and the bytes a run of `@spiral` needs with no call in a
    cycle: its own frame and `@deep`'s."""
    var n = 150_000
    var m = Module()
    var s = chained(m, "spiral", 0, calls)
    var d = deep(m, n)
    var exe = built(name, m^.func(s^).func(d^))
    var need = own(4) + own(n + 2)
    return (exe^, need)


def test_a_recursive_run_reserves_at_least_the_stack_of_its_calls_out_of_the_cycle() raises:
    """`@spiral` is recursive, so it asks for up to the process's stack
    limit, and never less than a run's stack with no call in a cycle. A
    limit of 1 MiB on data cannot hold that, and the report names those
    bytes."""
    var built_spiral = spiral("spiral", ["deep", "spiral"])
    var exe = built_spiral[0]
    var out = run_limited(data(), exe, ["@spiral", "5"])
    cannot_reserve(out, exe, figure(built_spiral[1]), "spiral")


def test_a_stack_limit_below_the_figure_leaves_a_recursive_run_its_figure() raises:
    """Under a stack limit of 1 MiB, below what `@spiral` needs with no
    call in a cycle, a run of it still gets exactly that, which the report
    of its recursion without end names. It calls itself before `@deep`, so
    a runtime that reserved more would fail fast, as it would under the
    limit on address space, which is far above what the run maps."""
    var built_spiral = spiral("spiral-limit", ["spiral", "deep"])
    var exe = built_spiral[0]
    var out = run_limited(["-s 1024", "-v 262144"], exe, ["@spiral", "5"])
    var want = Ran(
        2,
        "",
        String(
            exe,
            ": @spiral ran out of the ",
            figure(built_spiral[1]),
            " bytes of stack reserved for it\n",
        ),
    )
    assert_equal(report(out), report(want))


def ok(tool: String, args: List[String]) raises:
    """Runs `tool` with `args` and checks that it succeeds."""
    var out = run(tool, args)
    assert_equal(out.status, 0, out.stderr)


def test_a_fault_outside_the_guard_page_ends_the_run_by_the_signal() raises:
    """A fault outside the guard page is not a run that outgrew its stack:
    the handler leaves it alone, and it ends the run by SIGSEGV with nothing
    printed, as with no handler. Here `@seven` reads address 8 before it
    returns."""
    var m = Module()
    var s = seven(m)
    var program = compiled(m^.func(s^))
    assert_equal(program.module.count("\tret\n"), 1)
    var module = program.module.replace("\tret\n", "\tmovq\t8, %rax\n\tret\n")
    var dir = fresh("fault")
    write_file(String(dir, "/module.s"), module)
    write_file(String(dir, "/entry.s"), program.entry)
    for name in ["module", "entry"]:
        var s_path = String(dir, "/", name, ".s")
        var o_path = String(dir, "/", name, ".o")
        ok("as", ["--64", "-o", o_path, s_path])
    ok(
        "ld",
        [
            "-m",
            "elf_x86_64",
            "-static",
            "-e",
            "__funk_start",
            "-o",
            String(dir, "/fault"),
            String(dir, "/module.o"),
            String(dir, "/entry.o"),
        ],
    )
    var out = run_limited(["-c 0"], String(dir, "/fault"), ["@seven"])
    assert_equal(report(out), report(Ran(139, "", "")))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
