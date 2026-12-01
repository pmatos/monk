"""Helpers that the ports of funk's tests of `build`, `deep`,
`native`, `invoke`, `memory`, `loops`, `recursion`, calls, results,
`select`, branches, `icmp` and width changes share beyond
`monk_common`.
"""

from std.testing import assert_equal

from monk_common import module, spell, strip_prefix, strip_suffix, values
from monk_run import Ran, run_sh


def fill(template: String, names: List[String], vals: List[String]) -> String:
    """`template` with each `{NAME}` of `names` replaced by the value of
    `vals` at the same index, as Rust's `format!` fills its named
    arguments."""
    var text = template
    for i in range(len(names)):
        text = text.replace(String("{", names[i], "}"), vals[i])
    return text^


def opt(x: Optional[Int128]) -> String:
    """`x` as Rust's `{:?}` writes it: `Some(v)` or `None`."""
    if case .Some(v) = x:
        return String("Some(", v, ")")
    return "None"


def order(a: Int128, b: Int128) -> Int:
    """How `a` compares with `b`, as Rust's `Ordering`: -1 for less, 0 for
    equal and 1 for greater."""
    if a < b:
        return -1
    if a > b:
        return 1
    return 0


def i1(b: Bool) -> String:
    """The `i1` that says `b`: `true` is -1 read as signed."""
    return spell(1, Int128(-1) if b else Int128(0))


def forever(name: String, callee: String) -> String:
    return fill(
        """func {name}(%n: i64) -> i64 {
^entry:
  %one: i64 = const 1 @0
  %m: i64 = add %n, %one @0
  %r: i64 = call {callee} %m @0
  ret %r @0
}
""",
        ["name", "callee"],
        [name, callee],
    )


def parity(name: String, other: String, at_zero: String) -> String:
    return fill(
        """func @{name}(%n: i64) -> i1 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^stop, ^more @0
^stop:
  %r: i1 = const {at_zero} @0
  ret %r @0
^more:
  %one: i64 = const 1 @0
  %m: i64 = sub %n, %one @0
  %o: i1 = call @{other} %m @0
  ret %o @0
}
""",
        ["name", "other", "at_zero"],
        [name, other, at_zero],
    )


def recursive() -> String:
    """`@forever` calls itself without end; `@ping` and `@pong` call each
    other without end; `@outer` calls `@forever`, and `@"for ever"` calls
    itself. `@count` counts `%n` down to zero, one call at a time, and
    `@even` and `@odd` call each other `%n` times."""
    var count = """func @count(%n: i64) -> i64 {
^entry:
  %zero: i64 = const 0 @0
  %done: i1 = icmp eq %n, %zero @0
  cond_br %done, ^stop, ^more @0
^stop:
  ret %zero @0
^more:
  %one: i64 = const 1 @0
  %m: i64 = sub %n, %one @0
  %c: i64 = call @count %m @0
  %s: i64 = add %c, %one @0
  ret %s @0
}
"""
    var outer = """func @outer(%n: i64) -> i64 {
^entry:
  %r: i64 = call @forever %n @0
  ret %r @0
}
"""
    return module(
        [
            forever("@forever", "@forever"),
            forever("@ping", "@pong"),
            forever("@pong", "@ping"),
            outer,
            forever('@"for ever"', '@"for ever"'),
            count,
            parity("even", "odd", "true"),
            parity("odd", "even", "false"),
        ]
    )


def run_under(
    limits: List[String], exe: String, args: List[String]
) raises -> Ran:
    """Runs `exe` with `args` after `sh` sets each of `limits`, such as
    `-s 8192`, for the run's process only."""
    var script = String()
    for l in limits:
        script += String("ulimit ", l, " && ")
    script += 'exec "$@"'
    var argv: List[String] = [exe]
    argv.extend(args.copy())
    return run_sh(script, argv)


comptime LIMIT: UInt64 = 64 * 1024
"""The limit on data, in KiB, under which runs that never end are made
with no stack limit: 64 MiB."""


def run_limited(kib: UInt64, exe: String, args: List[String]) raises -> Ran:
    """Runs `exe` with `args` after `sh` limits the data it maps to `kib`
    KiB, and its address space to 16 MiB more."""
    return run_under(
        [String("-d ", kib), String("-v ", kib + 16 * 1024)], exe, args
    )


comptime GUARD = "-v 1048576"
"""A limit on the address space, 1 GiB, set with each stack limit below,
so that no run here can fill the machine: under it, a runtime that ignored
`ulimit -s` would fail a test that recurses without end instead, and under
`ulimit -s unlimited` the runtime halves memory and swap until the stack
fits, which still leaves far more than 8 MiB."""


def default_limits() -> List[String]:
    """The stack limit that Linux gives a process by default, 8 MiB."""
    return ["-s 8192", GUARD]


comptime DEFAULT_BYTES: UInt64 = 8192 * 1024


def unlimited() -> List[String]:
    """No stack limit (`RLIM_INFINITY`): a recursive run's stack is then as
    large as memory and swap, or under the guard as large as fits in it."""
    return ["-s unlimited", GUARD]


def ran_out(ran: Ran, program: String, name: String) raises -> UInt64:
    """Checks that `ran` is the report of a run of `name` by the program
    `program` that outgrew its stack, and returns the bytes it names: one
    line on standard error, nothing on standard output, exit status 2."""
    var err = ran.stderr
    assert_equal(ran.status, 2, err)
    assert_equal(ran.stdout, "", err)
    var why = String(
        "not the report of ", name, " outgrowing its stack: ", repr(err)
    )
    var head = String(program, ": ", name, " ran out of the ")
    guard case .Some(rest) = strip_prefix(err, head) else:
        raise Error(why)
    guard case .Some(n) = strip_suffix(
        rest, " bytes of stack reserved for it\n"
    ) else:
        raise Error(why)
    try:
        return UInt64(Int(n))
    except:
        raise Error(why)


def returned(ran: Ran, value: String) raises:
    """Checks that `ran` is a run that returned `value`."""
    assert_equal(ran.status, 0, ran.stderr)
    assert_equal(ran.stdout, values([value]))
    assert_equal(ran.stderr, "")
