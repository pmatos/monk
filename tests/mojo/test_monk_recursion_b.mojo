"""The stack of a recursive run
(`docs/decisions/x86-64-backend-executable.md#the-runs-stack`): recursion
that fits its stack returns, recursion that outgrows it reports exactly the
limit it had, and a SIGSEGV that is not a fault in the guard page still ends
the run. The second half of the port of funk's
`crates/funk/tests/recursion.rs`; `test_monk_recursion_a.mojo` has runs
that never end, and says why every run here is made under limits.
"""

from std.testing import TestSuite, assert_equal

from monk_common import build, module
from monk_common_a import (
    DEFAULT_BYTES,
    GUARD,
    default_limits,
    ran_out,
    recursive,
    returned,
    run_under,
    unlimited,
)
from monk_run import dir, read_text, run_sh


def small_limits() -> List[String]:
    """A small stack limit, 1 MiB."""
    return ["-s 1024", GUARD]


comptime SMALL_BYTES: UInt64 = 1024 * 1024


def odd_limits() -> List[String]:
    """A stack limit that is not a whole number of pages, 1023 KiB."""
    return ["-s 1023", GUARD]


comptime ODD_BYTES: UInt64 = 1023 * 1024 // 4096 * 4096
"""The bytes of `odd_limits` rounded down to a page, which the runtime
reserves."""


def large_limits() -> List[String]:
    """A large stack limit: 64 MiB."""
    return ["-s 65536", GUARD]


def test_recursion_that_fits_its_stack_returns() raises:
    """Recursion runs as deep as its stack allows: under the default limit
    far deeper than the 16 KiB of slack that a stack sized from one frame
    had, and with no stack limit deeper still."""
    var exe = build("recursion-fits", recursive())
    returned(run_under(default_limits(), exe, ["@count", "50000"]), "50000")
    returned(run_under(default_limits(), exe, ["@even", "50001"]), "false")
    returned(run_under(default_limits(), exe, ["@odd", "50001"]), "true")
    returned(run_under(unlimited(), exe, ["@count", "200000"]), "200000")
    returned(run_under(unlimited(), exe, ["@even", "100001"]), "false")
    returned(run_under(unlimited(), exe, ["@odd", "100001"]), "true")


def test_recursion_that_outgrows_a_small_stack_limit_runs_under_a_larger_one() raises:
    """A recursion that needs more stack than `ulimit -s` gives reports
    that it ran out of exactly the limit, rounded down to a page, and
    returns under a larger one. Each call of `@count` takes 80 bytes, so
    50,000 of them need about 4 MB and 200,000 about 16 MB."""
    var exe = build("recursion-limits", recursive())
    var program = exe
    var ran = run_under(small_limits(), exe, ["@count", "50000"])
    assert_equal(ran_out(ran, program, "@count"), SMALL_BYTES)
    ran = run_under(odd_limits(), exe, ["@count", "50000"])
    assert_equal(ran_out(ran, program, "@count"), ODD_BYTES)
    returned(run_under(default_limits(), exe, ["@count", "50000"]), "50000")
    ran = run_under(default_limits(), exe, ["@count", "200000"])
    assert_equal(ran_out(ran, program, "@count"), DEFAULT_BYTES)
    returned(run_under(large_limits(), exe, ["@count", "200000"]), "200000")


comptime SPIN_AND_SEGV = """"$1" @spin >"$2" </dev/null &
pid=$!
trap 'kill -9 "$pid" 2>/dev/null' EXIT
# Waits up to ten seconds, in steps of 5 ms, for the command `$1` to hold.
within_ten_seconds() {
  n=0
  until eval "$1"; do
    n=$((n + 1))
    if [ "$n" -gt 2000 ]; then echo "$2"; exit 1; fi
    sleep 0.005
  done
}
# SIGSEGV is signal 11: bit 10 of the mask of the signals it catches.
caught() {
  m=$(sed -n 's/^SigCgt:[[:space:]]*//p' "/proc/$pid/status" 2>/dev/null)
  [ -n "$m" ] && [ $((0x$m & 1024)) -ne 0 ]
}
# The run has ended once it is a zombie, or once sh has reaped it.
ended() {
  s=$(sed -n 's/^State:[[:space:]]*\\(.\\).*/\\1/p' "/proc/$pid/status" 2>/dev/null)
  [ -z "$s" ] || [ "$s" = Z ]
}
within_ten_seconds caught "the run never catches SIGSEGV"
kill -s SEGV "$pid" || exit 1
within_ten_seconds ended "SIGSEGV does not end the run"
wait "$pid"
echo "$?"
"""
"""Runs `$1 @spin`, its output in the file `$2`, waits until it catches
SIGSEGV, sends it one, and prints the exit status of the run once it ends:
128 plus the signal that ended it. The run is killed when the script ends,
so a failed test leaves no process running."""


def test_any_other_sigsegv_still_ends_the_run_by_the_signal() raises:
    """The handler reports only a fault in the guard page. Any other
    SIGSEGV, here one that another process sends, still ends the run by the
    signal."""
    var koan = module(
        [
            "func @spin() -> i64 {\n^entry:\n  br ^loop @0\n^loop:\n  br ^loop"
            " @0\n}\n"
        ]
    )
    var exe = build("recursion-spin", koan)
    var stdout = String(dir("recursion-spin-run"), "/stdout")
    var ran = run_sh(SPIN_AND_SEGV, [exe, stdout])
    assert_equal(ran.status, 0, String(ran.stdout, ran.stderr))
    assert_equal(ran.stdout, String(128 + 11, "\n"), ran.stderr)
    assert_equal(read_text(stdout), "")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
