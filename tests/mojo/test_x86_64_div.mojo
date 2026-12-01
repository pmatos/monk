"""The tests of funk's `lower/div.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_not_equal,
    assert_true,
)

from monk_x86_64.abi.abi import symbol
from monk_x86_64.lower.div import HELPER


def code() -> List[String]:
    """The helper's code: each line without its comment."""
    var out = List[String]()
    for l in String(HELPER).splitlines():
        var line = String(l)
        var hash = line.find("#")
        if hash:
            var kept = String(line[byte = : hash.value()])
            line = kept^
        out.append(line^)
    return out^


def starts_with_space(line: String) -> Bool:
    """Whether `line` starts with whitespace."""
    var b = line.as_bytes()
    return len(b) > 0 and (b[0] == 32 or (b[0] >= 9 and b[0] <= 13))


def count(lines: List[String], m: String) -> Int:
    """How many of `lines` start with `m`, past any leading whitespace."""
    var n = 0
    for l in lines:
        if String(l.strip()).startswith(m):
            n += 1
    return n


def test_the_helper_touches_only_caller_saved_registers() raises:
    """The routines touch no register that System V makes a callee save,
    at any size, and push as much as they pop
    (`docs/decisions/x86-64-backend-lowering.md#division-at-i128`)."""
    var saved = ["bx", "bl", "bh", "bp", "r12", "r13", "r14", "r15"]
    for line in code():
        for reg in saved:
            assert_false(String("%", reg) in line, line)
            assert_false(String("%e", reg) in line, line)
            assert_false(String("%r", reg) in line, line)
        assert_true(not ("%rsp" in line) and not ("%esp" in line), line)
    assert_equal(count(code(), "pushq"), count(code(), "popq"))


def test_the_helper_s_labels_stay_apart_from_the_module_s() raises:
    """Every label is a local `__funk_rt_` symbol, which no koan function's
    symbol is, or starts with `.Lrt_div128_`, which no block's or
    function's local label does
    (`docs/decisions/x86-64-backend-lowering.md#division-at-i128`)."""
    var labels = List[String]()
    for l in code():
        if l.endswith(":") and not starts_with_space(l):
            labels.append(String(l[byte = : l.byte_length() - 1]))
    assert_equal(len(labels), 9)
    for label in labels:
        assert_true(
            label.startswith("__funk_rt_") or label.startswith(".Lrt_div128_"),
            label,
        )
        assert_not_equal(symbol(label), label)
    for l in code():
        assert_false(".globl" in l)
    for routine in ["sdiv", "udiv", "srem", "urem"]:
        var name = String("__funk_rt_", routine, "128:")
        var found = False
        for l in code():
            if l == name:
                found = True
        assert_true(found, name)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
