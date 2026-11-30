"""The tests of G0's lexer and of the sources it reads: the port of the
tests of funk's `crates/funk-ir/tests/g0_scan/mod.rs` and
`crates/funk-ir/tests/g0_scan/sources.rs`, which run in funk's `g0` test.
The lexer reads Rust here, as funk's does; `test_g0.mojo` checks its
reading of Mojo."""

from std.os import listdir, makedirs, remove, rmdir
from std.os.path import isdir
from std.tempfile import mkdtemp
from std.testing import assert_equal, assert_true, TestSuite

from g0_scan import (
    Tok,
    TestMod,
    code,
    enum_variants,
    ident_of,
    str_of,
    test_modules,
    tokens,
)
from g0_sources import generic_sources, test_module_files


def strs_of(ts: List[Tok]) -> List[String]:
    """The texts of the string literals among `ts`."""
    var out = List[String]()
    for t in ts:
        var s = str_of(t)
        if s:
            out.append(s.value())
    return out^


def has_ident(ts: List[Tok], w: String) -> Bool:
    """Whether `ts` holds the identifier `w`."""
    for t in ts:
        var i = ident_of(t)
        if i and i.value() == w:
            return True
    return False


def test_the_lexer_sees_code_only() raises:
    var src = (
        "\n"
        + '//! "add" in a doc comment, and `Op::new("ret", here)`.\n'
        + '/* "sub" /* nested "mul" */ still "xor" */\n'
        + "fn f<'a>(x: &'a str) -> char {\n"
        + '    let _ = ("const", r#"br "quoted""#, b"or", \'"\', \'\\\'\','
        ' "\\"ret\\"");\n'
        + "    'x' // \"and\"\n"
        + "}\n"
        + "#[cfg(test)]\n"
        + "mod tests {\n"
        + '    fn g() { let _ = "call"; }\n'
        + "}\n"
        + "#[cfg(test)]\n"
        + 'const ICMP: &str = "icmp";\n'
        + "#[cfg(test)]\n"
        + 'const OPS: [&str; 2] = ["add", "sub"];\n'
        + "#[cfg(test)]\n"
        + 'fn h() -> [u8; 1] { let _ = "ret"; [0; 1] }\n'
        + "#[cfg(test)]\n"
        + "struct S(&'static str);\n"
        + "enum E<T> { #[default] Add, Sub(T), CondBr { x: [u8; 2] }, Ret ="
        " 3 }\n"
        + "enum F { X }\n"
    )
    var ts = code(tokens(src))
    var want: List[String] = [
        "const",
        'br "quoted"',
        "or",
        '\\"ret\\"',
    ]
    assert_equal(strs_of(ts), want)
    assert_true(not has_ident(ts, "tests"))
    assert_true(not has_ident(ts, "ICMP"))
    assert_true(not has_ident(ts, "OPS"))
    assert_true(not has_ident(ts, "S"))
    var es = enum_variants(ts)
    var names = List[String]()
    for e in es:
        names.append(e[0])
    var enums: List[String] = ["E", "F"]
    assert_equal(names, enums)
    var e_variants: List[String] = ["Add", "Sub", "CondBr", "Ret"]
    var f_variants: List[String] = ["X"]
    assert_equal(es[0][1], e_variants)
    assert_equal(es[1][1], f_variants)


def test_the_lexer_finds_the_test_modules() raises:
    var src = (
        "\n"
        + "#[cfg(test)]\n"
        + "mod more_tests;\n"
        + "#[cfg(test)]\n"
        + '#[path = "t.rs"]\n'
        + "pub(crate) mod tests;\n"
        + '#[path = "p.rs"] #[cfg(test)] mod inline { mod deeper; }\n'
        + "mod real;\n"
        + "#[cfg(not(test))]\n"
        + "mod not_a_test;\n"
        + "#[cfg(test)]\n"
        + "use std::fmt;\n"
        + "mod after_a_test_use;\n"
    )
    var found = test_modules(tokens(src))
    var want: List[TestMod] = [
        TestMod("more_tests", None),
        TestMod("tests", String("t.rs")),
        TestMod("inline", String("p.rs")),
    ]
    assert_equal(len(found), len(want))
    for k in range(len(want)):
        assert_true(found[k] == want[k], String(found[k]))


def test_a_test_modules_files_are_found_as_rustc_finds_them() raises:
    var cases: List[Tuple[String, TestMod, String, String]] = [
        (
            "src/verify/cfg.rs",
            TestMod("more_tests", None),
            "src/verify/cfg/more_tests.rs",
            "src/verify/cfg/more_tests/",
        ),
        (
            "src/verify/mod.rs",
            TestMod("tests", None),
            "src/verify/tests.rs",
            "src/verify/tests/",
        ),
        (
            "src/lib.rs",
            TestMod("tests", String("t.rs")),
            "src/t.rs",
            "src/t/",
        ),
        (
            "src/a/b.rs",
            TestMod("t", String("../x/mod.rs")),
            "src/x/mod.rs",
            "src/x/",
        ),
    ]
    for c in cases:
        var want: List[String] = [c[2], c[3]]
        assert_equal(test_module_files(c[0], c[1]), want)


def remove_tree(path: String) raises:
    """Removes the directory `path` and everything under it."""
    for name in listdir(path):
        var p = String(path, "/", name)
        if isdir(p):
            remove_tree(p)
        else:
            remove(p)
    rmdir(path)


def test_the_files_of_a_test_module_are_not_checked() raises:
    var root = String(mkdtemp(), "/g0-sources")
    var files: List[Tuple[String, String]] = [
        (
            "src/lib.rs",
            'pub mod verify;\n#[cfg(test)]\n#[path = "t.rs"]\nmod t;\n',
        ),
        ("src/t.rs", 'const OP: &str = "add";\n'),
        ("src/verify/mod.rs", "mod cfg;\n"),
        ("src/verify/cfg.rs", "#[cfg(test)]\nmod more_tests;\nmod kept;\n"),
        ("src/verify/cfg/kept.rs", ""),
        ("src/verify/cfg/more_tests.rs", "mod deeper;\n"),
        ("src/verify/cfg/more_tests/deeper.rs", ""),
        ("src/dialects/core.rs", ""),
    ]
    for f in files:
        var path = String(root, "/", f[0])
        var slash = path.rfind("/")
        makedirs(String(path[byte = : slash.value()]), exist_ok=True)
        with open(path, "w") as out:
            out.write(f[1])
    var found = List[String]()
    for s in generic_sources(root):
        found.append(s[0])
    var want: List[String] = [
        "src/lib.rs",
        "src/verify/cfg.rs",
        "src/verify/cfg/kept.rs",
        "src/verify/mod.rs",
    ]
    assert_equal(found, want)
    remove_tree(String(root.removesuffix("/g0-sources")))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
