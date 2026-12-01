"""The tests of funk's `lower/farith.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_not_equal,
    assert_true,
)

from monk_x86_64.abi.abi import symbol
from monk_x86_64.lower.farith import HELPER, HELPER_STACK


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
    and push as much as they pop."""
    var saved = ["bx", "bl", "bh", "bp", "r12", "r13", "r14", "r15"]
    for line in code():
        for reg in saved:
            assert_false(String("%", reg) in line, line)
            assert_false(String("%e", reg) in line, line)
            assert_false(String("%r", reg) in line, line)
        for xmm in range(3, 16):
            assert_false(String("%xmm", xmm) in line, line)
    assert_equal(count(code(), "pushq"), count(code(), "popq"))


def test_the_helper_s_labels_stay_apart_from_the_module_s() raises:
    """Every label is a local `__funk_rt_` symbol, or starts with
    `.Lrt_fma`, which no block's or function's local label does."""
    var labels = List[String]()
    for l in code():
        if l.endswith(":") and not starts_with_space(l):
            labels.append(String(l[byte = : l.byte_length() - 1]))
    for label in labels:
        assert_true(
            label.startswith("__funk_rt_") or label.startswith(".Lrt_fma"),
            label,
        )
        assert_not_equal(symbol(label), label)
    assert_true("__funk_rt_fmaf" in labels and "__funk_rt_fma" in labels)
    for l in code():
        assert_false(".globl" in l)


def at(lines: List[String], label: String) raises -> Int:
    """The index of the line `label` in `lines`."""
    for i in range(len(lines)):
        if lines[i] == label:
            return i
    raise Error(String(label, " is not a line"))


def test_the_helper_s_stack_is_its_return_address_and_one_word() raises:
    """The routines go no deeper than `HELPER_STACK` says:
    `__funk_rt_fmaf` pushes one word and calls nothing, `__funk_rt_fma`
    pushes nothing and calls only `.Lrt_fma_unpack`, which, from its
    label to the end of the file, pushes and calls nothing."""
    var lines = List[String]()
    for l in code():
        lines.append(String(l.strip()))
    var fmaf = at(lines, "__funk_rt_fmaf:")
    var fma = at(lines, "__funk_rt_fma:")
    var unpack = at(lines, ".Lrt_fma_unpack:")
    assert_true(fmaf < fma and fma < unpack)
    var f32s = List[String](lines[fmaf:fma])
    var f64s = List[String](lines[fma:unpack])
    var leaf = List[String](lines[unpack:])
    assert_equal(count(f32s, "pushq"), 1)
    assert_equal(count(f32s, "call"), 0)
    assert_equal(count(f64s, "pushq"), 0)
    for call in f64s:
        if call.startswith("call"):
            assert_true(call.endswith(".Lrt_fma_unpack"), call)
    assert_equal(count(leaf, "pushq"), 0)
    assert_equal(count(leaf, "call"), 0)
    assert_equal(HELPER_STACK, 8 + 8)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
