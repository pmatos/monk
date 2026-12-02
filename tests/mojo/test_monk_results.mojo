"""Functions and calls with any number of results (pmatos/funk#31), run natively at
every width the backend lowers: the port of funk's
`crates/funk/tests/results.rs`. One or two results come back in `%rax` and
`%rdx`, and more in a result area that the caller provides, whose address
the call passes first (ADR-2026-10-30-1232). Each caller here uses every
result of its calls and passes some on to another call, and the executable
prints every result, in order. Sums that wrap leave bits above the width in
their slots, such as 128 for `127 + 1` at `i8`, so each reader must read
only the low bits. `test_monk_results_more.mojo` has mixed widths, calls
with more than six arguments, and recursion.
"""

from std.testing import TestSuite

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, module, spell, wrap
from monk_common_a import fill


def text(w: UInt32) -> String:
    """The functions of one width `w`, which are these.

    - `@none_W` returns nothing, and `@call_none_W` calls it and returns
      its argument;
    - `@two_W` returns `a + b` and `a`, in registers;
    - `@three_W` returns `a - b`, `a + b` and `b`, in memory;
    - `@eight_W` returns `a`, `a + 1`, ... `a + 7`;
    - `@use_W` calls `@three_W`, passes two of its results on to
      `@two_W` and one to `@eight_W`, and returns something of each call:
      `two`'s first result, `eight`'s last and `three`'s last.
    """
    var t = String("i", w)
    var one = spell(w, 1)
    var types = List[String]()
    for _ in range(8):
        types.append(t)
    var eight = String(
        "func @eight_", w, "(%a: ", t, ") -> ", String(", ").join(types)
    )
    eight += " {\n^entry:\n"
    eight += String("  %one: ", t, " = const ", one, " @0\n")
    eight += String("  %a0: ", t, " = add %a, %one @0\n")
    for k in range(1, 7):
        eight += String("  %a", k, ": ", t, " = add %a", k - 1, ", %one @0\n")
    eight += "  ret %a, %a0, %a1, %a2, %a3, %a4, %a5, %a6 @0\n}\n"
    return fill(
        """func @none_{w}(%a: {t}) {
^entry:
  %b: {t} = add %a, %a @0
  ret @0
}

func @call_none_{w}(%a: {t}) -> {t} {
^entry:
  call @none_{w} %a @0
  ret %a @0
}

func @two_{w}(%a: {t}, %b: {t}) -> {t}, {t} {
^entry:
  %s: {t} = add %a, %b @0
  ret %s, %a @0
}

func @three_{w}(%a: {t}, %b: {t}) -> {t}, {t}, {t} {
^entry:
  %d: {t} = sub %a, %b @0
  %s: {t} = add %a, %b @0
  ret %d, %s, %b @0
}

{eight}
func @use_{w}(%a: {t}, %b: {t}) -> {t}, {t}, {t} {
^entry:
  %d: {t}, %s: {t}, %c: {t} = call @three_{w} %a, %b @0
  %x: {t}, %y: {t} = call @two_{w} %d, %s @0
  %e0: {t}, %e1: {t}, %e2: {t}, %e3: {t}, %e4: {t}, %e5: {t}, %e6: {t}, %e7: {t} = call @eight_{w} %y @0
  ret %x, %e7, %c @0
}
""",
        ["w", "t", "eight"],
        [String(w), t, eight],
    )


def spelled(w: UInt32, vals: List[Int128]) -> List[String]:
    var res = List[String]()
    for v in vals:
        res.append(spell(w, wrap(w, v)))
    return res^


def check(
    exe: String, name: String, w: UInt32, args: List[Int128], want: List[Int128]
) raises:
    var line: List[String] = [String("@", name, "_", w)]
    line.extend(spelled(w, args))
    expect(exe, line, spelled(w, want))


def test_functions_return_none_one_two_three_and_eight_values_at_every_width() raises:
    for w in one_register():
        var exe = build(String("results-", w), module([text(w)]))
        for a in boundaries(w):
            check(exe, "none", w, [a], List[Int128]())
            check(exe, "call_none", w, [a], [a])
            var eight = List[Int128]()
            for k in range(8):
                eight.append(a + Int128(k))
            check(exe, "eight", w, [a], eight)
            for b in boundaries(w):
                check(exe, "two", w, [a, b], [a + b, a])
                check(exe, "three", w, [a, b], [a - b, a + b, b])
                var d = a - b
                var s = a + b
                var x = d + s
                var y = d
                check(exe, "use", w, [a, b], [x, y + 7, b])


def test_the_executable_prints_every_result_in_order() raises:
    """A function of no result prints an empty list, and one that ignores
    some results of its call still reads the others."""
    var exe = build("results-order", module([text(64)]))
    expect(exe, ["@none_64", "5"], List[String]())
    expect(exe, ["@three_64", "7", "2"], ["5", "9", "2"])
    expect(
        exe,
        ["@eight_64", "9223372036854775806"],
        [
            "9223372036854775806",
            "9223372036854775807",
            "-9223372036854775808",
            "-9223372036854775807",
            "-9223372036854775806",
            "-9223372036854775805",
            "-9223372036854775804",
            "-9223372036854775803",
        ],
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
