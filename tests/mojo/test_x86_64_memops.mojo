"""The tests of funk's lower/memops.rs."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_x86_64.abi.abi import symbol
from monk_x86_64.lower.memops import HELPER, HELPER_STACK
from x86_64_common import shown
from x86_64_memory_common import body, matches, unlowered


def code() -> List[String]:
    """The helper's code: each line without its comment, trimmed."""
    var out = List[String]()
    for l in String(HELPER).splitlines():
        var line = String(l)
        var hash = line.find("#")
        var kept = line.copy()
        if hash:
            kept = String(line[byte = : hash.value()])
        out.append(String(kept.strip()))
    return out^


def is_alnum(c: UInt8) -> Bool:
    """Whether the byte is an ASCII letter or digit."""
    return (
        (c >= 48 and c <= 57) or (c >= 65 and c <= 90) or (c >= 97 and c <= 122)
    )


def count(lines: List[String], m: String) -> Int:
    """How many of the lines are m."""
    var n = 0
    for l in lines:
        if l == m:
            n += 1
    return n


def test_the_helper_touches_only_caller_saved_registers() raises:
    """The routines touch no general register but %rax, %rcx, %rsi and
    %rdi, which System V lets a callee clobber, read %rdx, push nothing,
    call nothing, and clear the direction flag after each time they set
    it."""
    var allowed = ["rax", "eax", "rcx", "rdx", "rsi", "esi", "rdi"]
    for line in code():
        var parts = line.split("%")
        for i in range(1, len(parts)):
            var reg = String()
            for c in parts[i].as_bytes():
                if not is_alnum(c):
                    break
                reg += chr(Int(c))
            assert_true(reg in allowed, line)
        assert_true(not line.startswith("call") and not line.startswith("push"))
    var lines = code()
    assert_equal(count(lines, "std"), 1)
    assert_equal(count(lines, "cld"), 1)
    var std = -1
    for i in range(len(lines)):
        if lines[i] == "std":
            std = i
            break
    assert_true(std >= 0)
    assert_true(
        lines[std + 1] == "rep movsb"
        and lines[std + 2] == "cld"
        and lines[std + 3] == "ret"
    )
    assert_equal(HELPER_STACK, 8)


def test_the_helper_s_labels_stay_apart_from_the_module_s() raises:
    """Every label is a local __funk_rt_ symbol, which no koan function's
    symbol is, or starts with .Lrt_mem_, which no block's or function's
    local label does."""
    var lines = code()
    var labels = List[String]()
    for l in lines:
        if l.endswith(":"):
            labels.append(String(l[byte = : l.byte_length() - 1]))
    assert_equal(len(labels), 4)
    for label in labels:
        assert_true(
            label.startswith("__funk_rt_") or label.startswith(".Lrt_mem_"),
            label,
        )
        assert_true(symbol(label) != label)
    for l in lines:
        assert_false(".globl" in l)
    for op in ["memcpy", "memmove", "memset"]:
        var name = String("__funk_rt_", op, ":")
        assert_true(name in lines, name)


def test_each_op_calls_its_routine_with_its_length_zero_extended() raises:
    var asm = body(
        String(
            (
                "func @f(%d: ptr, %s: ptr, %v: i8, %a: i1, %b: i8, %c: i16, %e:"
                " i32, "
            ),
            "%g: i64) {\n^entry:\n  memcpy nonatomic %d, %s, %a @0\n  ",
            (
                "memmove nonatomic %d, %s, %b @0\n  memset nonatomic %d, %v, %c"
                " @0\n  "
            ),
            (
                "memcpy nonatomic %d, %s, %e @0\n  memmove nonatomic %d, %s, %g"
                " @0\n  "
            ),
            "ret @0\n}",
        )
    )
    var cases: List[Tuple[String, String]] = [
        (String("\tandl\t$1, %edx\n"), String("memcpy")),
        (String("\tmovzbl\t%dl, %edx\n"), String("memmove")),
        (String("\tmovzwl\t%dx, %edx\n"), String("memset")),
        (String("\tmovl\t%edx, %edx\n"), String("memcpy")),
        (String("\tmovq\t-64(%rbp), %rdx\n"), String("memmove")),
    ]
    for c in cases:
        var call = String(c[0], "\tcall\t__funk_rt_", c[1], "\n")
        assert_true(call in asm, String(call, "\n", asm))
    for routine in ["memcpy", "memmove", "memset"]:
        var label = String("\n__funk_rt_", routine, ":\n")
        assert_equal(matches(asm, label), 1, asm)


def test_an_i128_length_past_64_bits_saturates() raises:
    var asm = body(
        String(
            "func @f(%d: ptr, %v: i8, %n: i128) {\n^entry:\n  ",
            "memset nonatomic %d, %v, %n @0\n  ret @0\n}",
        )
    )
    assert_true(
        String(
            "\tmovq\t$-1, %rcx\n\ttestq\t%rax, %rax\n\tcmovnzq\t%rcx, %rdx\n\t",
            "call\t__funk_rt_memset\n",
        )
        in asm,
        asm,
    )


def test_a_module_with_no_copy_carries_no_routine() raises:
    var asm = body("func @f(%a: i64) -> i64 {\n^entry:\n  ret %a @0\n}")
    assert_true("__funk_rt_mem" not in asm, asm)


def test_a_copy_or_set_in_a_memory_of_16_bit_units_is_reported_at_its_pointer() raises:
    for op in [
        "memcpy nonatomic %d, %d, %n",
        "memmove nonatomic %d, %d, %n",
        "memset nonatomic %d, %v, %n",
    ]:
        var text = String(
            "layout memory(1, unit(16), pointer(64), little)\n\n",
            "func @f(%d: ptr(1), %v: i16, %n: i64) {\n^entry:\n  ",
            op,
            " @0\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n",
        )
        var ds = unlowered(text)
        assert_equal(len(ds), 1, shown(ds))
        assert_true(ds[0].message.startswith("parameter %d:"), shown(ds))
        assert_true("memory 1 of 16-bit units" in ds[0].message, shown(ds))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
