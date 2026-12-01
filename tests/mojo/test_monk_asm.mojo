"""`monk asm`: the assembly of a module's functions, and its reports: the
port of funk's `crates/funk/tests/asm.rs`.
"""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_run import SEVEN, file, monk

comptime ODD = (
    "func @odd(%a: i7) -> i7 {\n^entry:\n  ret %a @1\n}\n\nlocs {\n  @1 ="
    " unknown\n}\n"
)


def test_asm_prints_the_assembly_of_the_functions_with_a_comment_for_each_op() raises:
    var ran = monk(["asm", "-"], SEVEN)
    assert_equal(ran.status, 0, ran.stderr)
    var asm = ran.stdout
    assert_true("seven:" in asm, asm)
    assert_true("# %c: i32 = const 7 @0" in asm, asm)
    assert_false("_start" in asm, String("the entry file is not shown: ", asm))


def test_asm_json_holds_the_same_assembly_as_text() raises:
    var plain = monk(["asm", "-"], SEVEN).stdout
    var ran = monk(["asm", "--json", "-"], SEVEN)
    assert_equal(ran.status, 0, ran.stderr)
    var report = ran.stdout
    assert_true('"verdict":"accepted"' in report, report)
    var escaped = (
        plain.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\t", "\\t")
    )
    assert_true(String('"text":"', escaped, '"') in report, report)


def test_asm_reports_what_the_backend_cannot_lower_with_its_location() raises:
    var ran = monk(["asm", "--json", "-"], ODD)
    assert_equal(ran.status, 1)
    var report = ran.stdout
    assert_true('"verdict":"unsupported"' in report, report)
    assert_true('"loc":{"ref":1' in report, report)
    assert_false('"text"' in report, report)
    var plain = monk(["asm", "-"], ODD)
    assert_equal(plain.status, 1)
    assert_true(plain.stdout == "")
    assert_true("not i7" in plain.stderr)


def test_asm_rejects_a_module_that_is_not_valid_and_takes_one_file() raises:
    var bad = (
        "func @f() -> i32 {\n^entry:\n  ret @0\n}\n\nlocs {\n  @0 ="
        " unknown\n}\n"
    )
    var ran = monk(["asm", "--json", "-"], bad)
    assert_equal(ran.status, 1)
    assert_true('"verdict":"validation-error"' in ran.stdout)
    var a = file("asm-a.koan", SEVEN)
    ran = monk(["asm", a, a])
    assert_equal(ran.status, 2)
    assert_true("asm takes one FILE" in ran.stderr)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
