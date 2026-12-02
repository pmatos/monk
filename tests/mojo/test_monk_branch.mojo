"""`br` and `cond_br` (pmatos/funk#19), run natively at every width the backend
lowers: block arguments that swap, rotate and pass one value to several
arguments on every trip round a loop, which the branch copies as one
parallel move (`docs/decisions/x86-64-backend-lowering.md#block-arguments`),
and conditions whose slots hold bits above bit 0, which `cond_br` must not
read (`docs/decisions/x86-64-backend.md#values-and-widths`). The port of
funk's `crates/funk/tests/branch.rs`.
"""

from std.testing import TestSuite

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, module, spell, wrap
from monk_common_a import fill


def shuffle_texts(name: String, w: UInt32, next: String) -> List[String]:
    """A loop at `iW` over `^loop(%x, %y, %z, %k: i8)` that passes `next`,
    the three values in some order, while `%k` is above zero, counting
    `%k` down, then returns `%x`, `%y` or `%z`: one function for each."""
    var texts = List[String]()
    for result in ["x", "y", "z"]:
        texts.append(
            fill(
                """func @{name}_{out}_{w}(%a: i{w}, %b: i{w}, %c: i{w}, %n: i8) -> i{w} {
^entry:
  br ^loop(%a, %b, %c, %n) @0
^loop(%x: i{w}, %y: i{w}, %z: i{w}, %k: i8):
  %zero: i8 = const 0 @0
  %more: i1 = icmp sgt %k, %zero @0
  %one: i8 = const 1 @0
  %k1: i8 = sub %k, %one @0
  cond_br %more, ^loop({next}, %k1), ^exit(%{out}) @0
^exit(%r: i{w}):
  ret %r @0
}
""",
                ["name", "out", "w", "next"],
                [name, result, String(w), next],
            )
        )
    return texts^


def shuffles() -> List[Tuple[String, String]]:
    """The loops of this file: each one's name and what its `br` passes.
    `step` models each."""
    return [
        ("swap", "%y, %x, %z"),
        ("rotate", "%y, %z, %x"),
        # Into x and y from x, so x's old value goes to two arguments.
        ("fan", "%x, %x, %y"),
        # z and x swap, and x's old value also goes to y.
        ("mix", "%z, %x, %x"),
    ]


def step(name: String, s: List[Int128]) raises -> List[Int128]:
    """How one trip round the loop `name` changes `(x, y, z)`."""
    if name == "swap":
        return [s[1], s[0], s[2]]
    if name == "rotate":
        return [s[1], s[2], s[0]]
    if name == "fan":
        return [s[0], s[0], s[1]]
    if name == "mix":
        return [s[2], s[0], s[0]]
    raise Error("no shuffle ", name)


def test_block_arguments_swap_rotate_and_fan_out_round_a_loop_at_every_width() raises:
    for w in one_register():
        var texts = List[String]()
        for sh in shuffles():
            texts.extend(shuffle_texts(sh[0], w, sh[1]))
        var exe = build(String("branch-shuffle-", w), module(texts))
        var b = boundaries(w)
        var last = b[len(b) - 1]
        var starts: List[List[Int128]] = [
            [b[0], last, b[1]],
            [last, b[0], b[0]],
            [wrap(w, 7), wrap(w, -3), wrap(w, 2)],
        ]
        var outs: List[String] = ["x", "y", "z"]
        for sh in shuffles():
            var name = sh[0]
            for start in starts:
                var state = start.copy()
                for n in range(7):
                    for i in range(3):
                        var all: List[String] = [
                            String("@", name, "_", outs[i], "_", w)
                        ]
                        for v in start:
                            all.append(spell(w, v))
                        all.append(String(n))
                        expect(exe, all, [spell(w, state[i])])
                    state = step(name, state)


def pick_texts(w: UInt32) -> List[String]:
    """Functions `(%c: i1, %a: iW, %b: iW) -> iW` that give `%a` when `%c`
    is true and `%b` when it is false, by a `cond_br` whose two edges both
    copy, passing `%a` and `%b` as arguments. In `@pick` the first
    successor's block comes next. In `@join` both successors name the block
    that comes next, so the edge in the middle of the branch must jump. In
    `@far` neither block comes next."""
    var sig = "func @{name}_{w}(%c: i1, %a: i{w}, %b: i{w}) -> i{w} {"
    var names: List[String] = ["name", "w"]
    return [
        fill(
            String(
                sig,
                """
^entry:
  cond_br %c, ^t(%a), ^e(%b) @0
^t(%x: i{w}):
  ret %x @0
^e(%y: i{w}):
  ret %y @0
}
""",
            ),
            names,
            ["pick", String(w)],
        ),
        fill(
            String(
                sig,
                """
^entry:
  cond_br %c, ^j(%a), ^j(%b) @0
^j(%x: i{w}):
  ret %x @0
}
""",
            ),
            names,
            ["join", String(w)],
        ),
        fill(
            String(
                sig,
                """
^entry:
  cond_br %c, ^t(%a), ^e(%b) @0
^m(%z: i{w}):
  ret %z @0
^t(%x: i{w}):
  br ^m(%x) @0
^e(%y: i{w}):
  br ^m(%y) @0
}
""",
            ),
            names,
            ["far", String(w)],
        ),
    ]


def test_cond_br_goes_by_its_condition_at_every_width() raises:
    for w in one_register():
        var exe = build(String("branch-pick-", w), module(pick_texts(w)))
        for name in ["pick", "join", "far"]:
            for a in boundaries(w):
                for b in boundaries(w):
                    var f = String("@", name, "_", w)
                    var sa = spell(w, a)
                    var sb = spell(w, b)
                    expect(exe, [f, "true", sa, sb], [spell(w, a)])
                    expect(exe, [f, "false", sa, sb], [spell(w, b)])


def low_texts() -> List[String]:
    """`@low_M(%v: iM) -> i8`: 1 when bit 0 of `%v` is set, else 0, by a
    `cond_br` on `trunc %v` to `i1`, whose slot holds all of `%v`'s
    bits. `@sum1(%p: i1, %q: i1) -> i8` does the same on `%p + %q`, whose
    slot holds 2 when both are `true`, and `@diff1` on `%p - %q`, which
    holds -1 for `false - true`. The `i1` also passes through a block
    argument before the second test, so the bits above bit 0 travel with
    it."""
    var tail = """  cond_br %c, ^one(%c), ^zero(%c) @0
^one(%x: i1):
  cond_br %x, ^t, ^e @0
^zero(%y: i1):
  cond_br %y, ^t, ^e @0
^t:
  %r1: i8 = const 1 @0
  ret %r1 @0
^e:
  %r0: i8 = const 0 @0
  ret %r0 @0
}
"""
    var texts = List[String]()
    for m in [8, 16, 32, 64]:
        texts.append(
            String(
                "func @low_",
                m,
                "(%v: i",
                m,
                ") -> i8 {\n^entry:\n  %c: i1 = trunc %v @0\n",
                tail,
            )
        )
    var names: List[String] = ["sum1", "diff1"]
    var ops: List[String] = ["add", "sub"]
    for i in range(2):
        texts.append(
            String(
                "func @",
                names[i],
                "(%p: i1, %q: i1) -> i8 {\n^entry:\n  %c: i1 = ",
                ops[i],
                " %p, %q @0\n",
                tail,
            )
        )
    return texts^


def expect_bit(exe: String, name: String, args: List[String], bit: Bool) raises:
    """Runs `@name` of `exe` on `args` and checks that it gives `bit`."""
    var all: List[String] = [name]
    all.extend(args.copy())
    expect(exe, all, ["1" if bit else "0"])


def test_cond_br_reads_bit_0_of_its_condition_and_nothing_above() raises:
    var exe = build("branch-low", module(low_texts()))
    var ms: List[UInt32] = [8, 16, 32, 64]
    for m in ms:
        var min = Int128(0) - (Int128(1) << Int128(m - 1))
        var vs: List[Int128] = [
            0,
            1,
            2,
            3,
            -1,
            -2,
            min,
            -min - 1,
            254,
            256,
            257,
        ]
        for raw in vs:
            var v = wrap(m, raw)
            expect_bit(exe, String("@low_", m), [String(v)], v & 1 == 1)
    var ps: List[String] = ["true", "true", "false", "false"]
    var qs: List[String] = ["true", "false", "true", "false"]
    var sums: List[Bool] = [False, True, True, False]
    var diffs: List[Bool] = [False, True, True, False]
    for i in range(4):
        expect_bit(exe, "@sum1", [ps[i], qs[i]], sums[i])
        expect_bit(exe, "@diff1", [ps[i], qs[i]], diffs[i])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
