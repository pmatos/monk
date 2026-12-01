"""The tests of funk's `lower/frem.rs`."""

from std.testing import (
    TestSuite,
    assert_equal,
    assert_false,
    assert_not_equal,
    assert_true,
)

from monk_x86_64.abi.abi import symbol
from monk_x86_64.lower.frem import HELPER, HELPER_STACK


def code() -> List[String]:
    """The helper's code: each line without its comment, trimmed."""
    var out = List[String]()
    for l in String(HELPER).splitlines():
        var line = String(l)
        var hash = line.find("#")
        if hash:
            var kept = String(line[byte = : hash.value()])
            line = kept^
        out.append(String(line.strip()))
    return out^


def count(lines: List[String], m: String) -> Int:
    """How many of `lines` start with `m`."""
    var n = 0
    for l in lines:
        if l.startswith(m):
            n += 1
    return n


def is_alphanumeric(b: Byte) -> Bool:
    """Whether `b` is an ASCII letter or digit."""
    return (
        (b >= 48 and b <= 57) or (b >= 65 and b <= 90) or (b >= 97 and b <= 122)
    )


def test_the_helper_touches_only_rax_xmm0_xmm1_and_the_x87_stack() raises:
    """The routines touch no general register but `%rax`, no SSE register
    but `%xmm0` and `%xmm1`, push as much as they pop, call nothing, and
    leave the x87 stack as they found it: each loads two values and
    pops two."""
    var allowed = ["rax", "ax", "ah", "rsp", "xmm0", "xmm1", "st"]
    for line in code():
        var parts = line.split("%")
        for k in range(1, len(parts)):
            var reg = String()
            for b in parts[k].as_bytes():
                if not is_alphanumeric(b):
                    break
                reg += chr(Int(b))
            assert_true(reg in allowed, line)
        assert_false(line.startswith("call"), line)
    assert_equal(count(code(), "pushq"), 4)
    assert_equal(count(code(), "popq"), 4)
    assert_equal(count(code(), "fld"), 8)
    assert_equal(count(code(), "fstp"), 8)
    assert_equal(HELPER_STACK, 8 + 8)


def test_each_routine_is_its_op_s_and_its_labels_stay_apart() raises:
    """Every label is a local `__funk_rt_` symbol, or starts with
    `.Lrt_f`, which no block's or function's local label does, and each
    routine runs the x87 instruction of its op."""
    var lines = code()
    for l in lines:
        if l.endswith(":"):
            var label = String(l[byte = : l.byte_length() - 1])
            assert_true(
                label.startswith("__funk_rt_") or label.startswith(".Lrt_f"),
                label,
            )
            assert_not_equal(symbol(label), label)
    for l in lines:
        assert_false(".globl" in l)
    var routines = [
        "__funk_rt_fremf",
        "__funk_rt_frem",
        "__funk_rt_fmodf",
        "__funk_rt_fmod",
    ]
    var instructions = ["fprem1", "fprem1", "fprem", "fprem"]
    for i in range(len(routines)):
        var start = -1
        for k in range(len(lines)):
            if lines[k] == String(routines[i], ":"):
                start = k
                break
        assert_true(start >= 0, routines[i])
        var end = -1
        for k in range(start, len(lines)):
            if lines[k] == "ret":
                end = k
                break
        assert_true(end >= 0, routines[i])
        var body = List[String](lines[start:end])
        assert_equal(count(body, "fprem"), 1)
        assert_true(instructions[i] in body, routines[i])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
