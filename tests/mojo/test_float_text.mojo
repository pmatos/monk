"""The text of float constants on the shared cases of
`tests/dialects/float-text.cases`, which `lean/KoanTest/FloatText.lean`
reads too: `scripts/harness/float_text.py`, an exact-rational reference,
computed every case, so Mojo, Lean and the reference agree on each spelling
and on how each decimal rounds (ADR-2026-11-11-1438). The port of funk's
`crates/funk-ir/tests/float_text.rs`."""

from std.testing import assert_equal, assert_true, TestSuite

from monk_ir.dialects.core.float_text import (
    float_constant,
    read_float,
    spell_float,
)

comptime CASES = "tests/dialects/float-text.cases"
"""The shared cases."""


def read_cases() raises -> String:
    """The text of the shared cases."""
    with open(CASES, "r") as f:
        return f.read()


def format(f: StringSpan) raises -> Tuple[UInt32, UInt32]:
    """The format `e,m`."""
    var parts = f.split(",")
    assert_equal(len(parts), 2, "a format is e,m")
    return (UInt32(atol(parts[0])), UInt32(atol(parts[1])))


def bits(b: StringSpan) raises -> UInt128:
    """The bits written `0x` and hexadecimal digits."""
    assert_true(b.startswith("0x"), "bits after 0x")
    var bits: UInt128 = 0
    for cp in b[byte=2:].codepoints():
        var n = Int(cp.to_u32())
        var d: Int
        if n >= 48 and n <= 57:
            d = n - 48
        elif n >= 97 and n <= 102:
            d = n - 87
        elif n >= 65 and n <= 70:
            d = n - 55
        else:
            raise Error(String("not hexadecimal: ", b))
        bits = bits * 16 + UInt128(d)
    return bits


def is_err(e: UInt32, m: UInt32, text: StringSpan) -> Bool:
    """Whether `float_constant` rejects `text`."""
    try:
        _ = float_constant(e, m, text)
        return False
    except:
        return True


def test_every_shared_case_holds() raises:
    var cases = read_cases()
    var at = cases.find("---\n")
    assert_true(Bool(at), "the cases follow ---")
    var body = String(cases[byte = at.value() + 4 :])
    var n = 0
    for line in body.splitlines():
        var words = line.split(" ")
        var l = String(line)
        if len(words) == 4 and words[0] == "spell":
            var (e, m) = format(words[1])
            assert_equal(spell_float(e, m, bits(words[2])), String(words[3]), l)
            var got = float_constant(e, m, words[3])
            assert_true(Bool(got) and got.value() == bits(words[2]), l)
        elif len(words) == 4 and words[0] == "read":
            var (e, m) = format(words[1])
            var got = read_float(e, m, words[2])
            assert_true(Bool(got) and got.value() == bits(words[3]), l)
            assert_true(is_err(e, m, words[2]), l)
        elif len(words) == 3 and words[0] == "reject":
            var (e, m) = format(words[1])
            assert_true(not read_float(e, m, words[2]), l)
            assert_true(is_err(e, m, words[2]), l)
        else:
            raise Error(String("not a case: ", line))
        n += 1
    assert_true(n > 400, String(n, " cases"))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
