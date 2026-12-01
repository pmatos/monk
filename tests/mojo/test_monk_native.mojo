"""Functions that `monk build` compiles run natively: parameters, `const`
and `add` at every width the backend lowers, parameters on the stack, and
functions with no result
(`docs/decisions/x86-64-backend-executable.md#running-one-function`): the
port of funk's `crates/funk/tests/native.rs`.
"""

from std.testing import TestSuite

from monk_x86_64.width import one_register

from monk_common import boundaries, build, expect, func, module, spell, wrap
from monk_run import read_text


def test_parameters_constants_and_add_run_at_every_width() raises:
    for w in one_register():
        var t = String("i", w)
        var vals = boundaries(w)
        var add = String("%s: ", t, " = add %a, %b")
        var one = String("%one: ", t, " = const ", spell(w, 1))
        var inc = String("%y: ", t, " = add %x, %one")
        var funcs: List[String] = [
            func("id", String("%x: ", t), t, ["ret %x"]),
            func("add", String("%a: ", t, ", %b: ", t), t, [add, "ret %s"]),
            func("inc", String("%x: ", t), t, [one, inc, "ret %y"]),
        ]
        for k in range(len(vals)):
            var c = String("%c: ", t, " = const ", spell(w, vals[k]))
            funcs.append(func(String("c", k), "", t, [c, "ret %c"]))
        var exe = build(String("width-", w), module(funcs))
        for k in range(len(vals)):
            var v = vals[k]
            var s = spell(w, v)
            expect(exe, ["@id", s], [s])
            expect(exe, [String("@c", k)], [s])
            expect(exe, ["@inc", s], [spell(w, wrap(w, v + 1))])
            for u in vals:
                var sum = spell(w, wrap(w, v + u))
                expect(exe, ["@add", s, spell(w, u)], [sum])


def test_a_function_with_no_result_returns_an_empty_list() raises:
    var exe = build(
        "none",
        module(
            [
                func("none", "", "", ["ret"]),
                func("unused", "%x: i64", "", ["%y: i64 = add %x, %x", "ret"]),
                func(
                    "ignored",
                    (
                        "%a: i1, %b: i8, %c: i16, %d: i32, %e: i64, %f: i8,"
                        " %g: i16"
                    ),
                    "",
                    ["ret"],
                ),
            ]
        ),
    )
    expect(exe, ["@none"], List[String]())
    expect(exe, ["@unused", "-9223372036854775808"], List[String]())
    expect(
        exe,
        ["@ignored", "true", "1", "2", "3", "4", "5", "6"],
        List[String](),
    )


def test_parameters_past_the_sixth_arrive_on_the_stack() raises:
    var types: List[String] = ["i1", "i8", "i16", "i32", "i64"]
    var args: List[String] = [
        "true",
        "-100",
        "-30000",
        "-2000000000",
        "-9000000000000000000",
        "false",
        "100",
        "30000",
        "2000000000",
        "9000000000000000000",
    ]
    for n in range(6, 11):
        var ps = List[String]()
        for j in range(n):
            ps.append(String("%a", j, ": ", types[j % 5]))
        var params = String(", ").join(ps)
        var funcs = List[String]()
        for j in range(n):
            var ret = String("ret %a", j)
            funcs.append(func(String("pick", j), params, types[j % 5], [ret]))
        var exe = build(String("stack-", n), module(funcs))
        for j in range(n):
            var argv: List[String] = [String("@pick", j)]
            for i in range(n):
                argv.append(args[i])
            expect(exe, argv, [args[j]])
    var ps = List[String]()
    for j in range(9):
        ps.append(String("%a", j, ": i64"))
    var sum = func(
        "sum",
        String(", ").join(ps),
        "i64",
        ["%s: i64 = add %a6, %a8", "%t: i64 = add %s, %a0", "ret %t"],
    )
    var exe = build("stack-sum", module([sum]))
    expect(
        exe,
        ["@sum", "1", "0", "0", "0", "0", "0", "20", "0", "300"],
        ["321"],
    )


def corpus(name: String) raises -> String:
    """The canonical text `tests/koan/canonical/NAME.koan`."""
    return read_text(String("tests/koan/canonical/", name, ".koan"))


def test_the_shared_corpus_builds_and_runs() raises:
    var exe = build("corpus-add", corpus("add"))
    expect(exe, ["@add3", "1", "2", "3"], ["6"])
    expect(exe, ["@add3", "2147483647", "1", "0"], ["-2147483648"])
    expect(
        exe,
        ["@double", "-4611686018427387905"],
        ["9223372036854775806"],
    )
    exe = build("corpus-seven", corpus("seven"))
    expect(exe, ["@seven"], ["7"])
    exe = build("corpus-names", corpus("names"))
    expect(exe, ["@names", "1", "2", "3"], ["105"])
    expect(exe, ["@names", "127", "1", "0"], ["-29"])
    exe = build("corpus-locations", corpus("locations"))
    expect(exe, ["@f", "3"], ["45"])
    exe = build("corpus-symbols", corpus("symbols"))
    var names: List[String] = [
        '@"1"',
        '@"a b"',
        '@""',
        '@"_ZN3foo$LT$E"',
        '@"tab\\tquote\\"slash\\\\line\\n"',
        '@"\\u{202e}hidden\\u{85}\\u{feff}\\u{1}"',
        '@"résumé"',
        "@_start.v2",
    ]
    for name in names:
        expect(exe, [name], List[String]())


def test_names_that_the_toolchain_uses_are_still_functions() raises:
    var names: List[String] = [
        "_end",
        "_edata",
        "__bss_start",
        "_GLOBAL_OFFSET_TABLE_",
        "__tls_get_addr",
        "_start",
        "__funk_start",
        "etext",
        "end",
        "main",
    ]
    var funcs = List[String]()
    for k in range(len(names)):
        var c = String("%c: i8 = const ", k)
        funcs.append(func(names[k], "", "i8", [c, "ret %c"]))
    var exe = build("toolchain-names", module(funcs))
    for k in range(len(names)):
        expect(exe, [String("@", names[k])], [String(k)])


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
