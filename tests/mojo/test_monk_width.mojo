"""`zext`, `sext` and `trunc` (pmatos/funk#17): `monk verify`'s verdicts on width
changes, and native runs at every pair of the widths the backend lowers
that validation admits, on the boundary values of the operand's width. A
value of `iM` is the low `M` bits of its slot, and the bits above are
unspecified (`docs/decisions/x86-64-backend.md#values-and-widths`), so each
change also runs on an operand that `add` computed, whose slot holds other
bits above `M` than an argument's. The port of funk's
`crates/funk/tests/width.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.width import width_changes
from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, func, module, spell, wrap
from monk_run import file, monk


def changed(op: String, m: UInt32, n: UInt32, v: Int128) raises -> Int128:
    """The result of `op` from `iM` to `iN` on `v`, a value of `iM` read
    as signed, read as signed at `iN`. `zext` keeps the unsigned value,
    `sext` the signed one, and `trunc` the low `N` bits, which is the
    signed value wrapped to `N` bits."""
    if op == "zext":
        return wrap(n, v % (Int128(1) << Int128(m)))
    if op == "sext" or op == "trunc":
        return wrap(n, v)
    raise Error("no width change ", op)


@fieldwise_init
struct Guard(Copyable, Movable):
    """One `#guard` of `lean/Koan/Core/Width.lean`."""

    var op: String
    var m: UInt32
    var n: UInt32
    var v: Int128
    var lean: Int128


def min(w: UInt32) -> Int128:
    return Int128(0) - (Int128(1) << Int128(w - 1))


def max(w: UInt32) -> Int128:
    return (Int128(1) << Int128(w - 1)) - 1


def test_the_results_are_those_that_lean_gives() raises:
    # `#guard`s of `lean/Koan/Core/Width.lean` (#66). Lean writes a result
    # as a natural number or a negative one; here it is wrapped to `N`.
    var guards: List[Guard] = [
        Guard("zext", 1, 8, -1, 1),
        Guard("sext", 1, 8, -1, -1),
        Guard("zext", 1, 64, 0, 0),
        Guard("sext", 1, 64, 0, 0),
        Guard("zext", 8, 32, 0, 0),
        Guard("sext", 8, 32, 1, 1),
        Guard("zext", 8, 32, -1, 255),
        Guard("sext", 8, 32, -1, -1),
        Guard("zext", 8, 64, min(8), 128),
        Guard("sext", 8, 64, min(8), -128),
        Guard("zext", 8, 9, max(8), 127),
        Guard("sext", 8, 9, max(8), 127),
        Guard("zext", 7, 8, min(7), 64),
        Guard("sext", 7, 8, min(7), -64),
        Guard("sext", 7, 33, max(7), 63),
        Guard("zext", 33, 64, -1, 8_589_934_591),
        Guard("sext", 33, 64, min(33), -4_294_967_296),
        Guard("trunc", 8, 1, 2, 0),
        Guard("trunc", 8, 1, -1, 1),
        Guard("trunc", 64, 1, min(64), 0),
        Guard("trunc", 8, 7, max(8), -1),
        Guard("trunc", 8, 7, 64, -64),
        Guard("trunc", 33, 7, min(33), 0),
        Guard("trunc", 33, 8, -1, -1),
        Guard("trunc", 33, 32, max(33), -1),
        Guard("trunc", 64, 33, min(64), 0),
        Guard("trunc", 64, 33, max(64), -1),
    ]
    for g in guards:
        assert_equal(
            changed(g.op, g.m, g.n, g.v),
            wrap(g.n, g.lean),
            String(g.op, " ", g.v, " from i", g.m, " to i", g.n),
        )


def allowed(op: String, m: UInt32, n: UInt32) -> Bool:
    """Whether `op` may change `iM` to `iN`."""
    if op == "trunc":
        return n < m
    return m < n


def functions(op: String) -> List[String]:
    """For each pair of the backend's widths that `op` may change, the
    functions `@OP_M_N(%a: iM) -> iN`, which changes `%a`, and
    `@OP_M_N_add(%a: iM, %b: iM) -> iN`, which changes `a + b`."""
    var funcs = List[String]()
    for m in one_register():
        for n in one_register():
            if not allowed(op, m, n):
                continue
            var tm = String("i", m)
            var tn = String("i", n)
            var change = String("%r: ", tn, " = ", op, " %a")
            funcs.append(
                func(
                    String(op, "_", m, "_", n),
                    String("%a: ", tm),
                    tn,
                    [change, "ret %r"],
                )
            )
            var sum = String("%s: ", tm, " = add %a, %b")
            change = String("%r: ", tn, " = ", op, " %s")
            funcs.append(
                func(
                    String(op, "_", m, "_", n, "_add"),
                    String("%a: ", tm, ", %b: ", tm),
                    tn,
                    [sum, change, "ret %r"],
                )
            )
    return funcs^


def runs_at_every_pair(op: String) raises:
    """Builds every change of `op` between the backend's widths, and runs
    each on every boundary value `v` of its operand's width: as an
    argument, and as the sum of `v - k` and `k` for every boundary value
    `k`. Where that sum wraps, as `max + 1` at `i8` does, the operand's
    slot holds bits above `M` that an argument's does not: zeros above a
    set top bit, or ones above a clear one."""
    var exe = build(String("width-", op), module(functions(op)))
    var pairs = 0
    for m in one_register():
        for n in one_register():
            if not allowed(op, m, n):
                continue
            pairs += 1
            var name = String("@", op, "_", m, "_", n)
            for v in boundaries(m):
                var want = spell(n, changed(op, m, n, v))
                expect(exe, [name, spell(m, v)], [want])
                for k in boundaries(m):
                    var a = spell(m, wrap(m, v - k))
                    expect(exe, [String(name, "_add"), a, spell(m, k)], [want])
    assert_equal(pairs, 10, op)


def test_zext_runs_at_every_pair_of_widths() raises:
    runs_at_every_pair("zext")


def test_sext_runs_at_every_pair_of_widths() raises:
    runs_at_every_pair("sext")


def test_trunc_runs_at_every_pair_of_widths() raises:
    runs_at_every_pair("trunc")


def test_sext_of_true_is_all_ones_and_zext_of_true_is_one() raises:
    var widths = one_register()
    var funcs = List[String]()
    for i in range(1, len(widths)):
        var n = widths[i]
        for op in ["zext", "sext"]:
            var line = String("%r: i", n, " = ", op, " %a")
            funcs.append(
                func(String(op, n), "%a: i1", String("i", n), [line, "ret %r"])
            )
    var exe = build("width-true", module(funcs))
    for i in range(1, len(widths)):
        var n = widths[i]
        expect(exe, [String("@zext", n), "true"], ["1"])
        expect(exe, [String("@sext", n), "true"], ["-1"])
        expect(exe, [String("@zext", n), "false"], ["0"])
        expect(exe, [String("@sext", n), "false"], ["0"])


def change_module(op: String, m: UInt32, n: UInt32, attrs: String) -> String:
    """A module whose function `@f` changes `%a: iM` to `iN` with `op`, at
    the location `@1`."""
    return String(
        "func @f(%a: i",
        m,
        ") -> i",
        n,
        " {\n^entry:\n  %r: i",
        n,
        " = ",
        op,
        attrs,
        " %a @1\n  ret %r @0\n}\n\n",
        'locs {\n  @0 = unknown\n  @1 = "w.c":2:3 to 2:9\n}\n',
    )


def test_verify_rejects_a_change_to_the_same_width_or_back_with_its_ir_location() raises:
    var ms: List[UInt32] = [8, 32, 1, 8, 32]
    var ns: List[UInt32] = [8, 32, 1, 32, 8]
    for op in width_changes():
        for i in range(len(ms)):
            var m = ms[i]
            var n = ns[i]
            if allowed(op, m, n):
                continue
            var path = file(
                String(op, "-", m, "-", n, ".koan"), change_module(op, m, n, "")
            )
            var ran = monk(["verify", "--json", path])
            assert_equal(ran.status, 1)
            var rule: String
            if op == "trunc":
                rule = "strictly narrows, from iM to iN with N < M"
            else:
                rule = "strictly widens, from iM to iN with M < N"
            var expected = String(
                '"verdict":"validation-error","diagnostics":[{"kind":"validation-error","message":"',
                op,
                " ",
                rule,
                ", not from i",
                m,
                " to i",
                n,
                '","func":"f","block":"entry","op":0,"loc":{"ref":1,"location":"\\"w.c\\":2:3',
                ' to 2:9"}}]}',
            )
            var json = ran.stdout
            assert_true(json.endswith(String(expected, "\n")), json)


def test_verify_rejects_an_attribute_on_a_width_change_at_its_text_position() raises:
    var attrs: List[String] = [" nuw", " nsw", " exact", " 1"]
    for op in width_changes():
        var m: UInt32 = 8
        var n: UInt32 = 32
        if op == "trunc":
            m = 32
            n = 8
        for attr in attrs:
            var path = file(
                String(op, "-attr.koan"), change_module(op, m, n, attr)
            )
            var ran = monk(["verify", path])
            assert_equal(ran.status, 1)
            var err = ran.stderr
            var col = 12 if n < 10 else 13
            var head = String(
                path,
                ":3:",
                col,
                ": parse error: op ",
                op,
                " does not decode: ",
                op,
                " takes no attributes",
            )
            assert_true(err.startswith(head), err)
        var valid = file(String(op, "-valid.koan"), change_module(op, m, n, ""))
        var ran = monk(["verify", valid])
        assert_equal(ran.status, 0, ran.stderr)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
