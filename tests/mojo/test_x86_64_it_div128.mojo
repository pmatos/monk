"""The port of funk's `crates/funk-x86-64/tests/div128.rs`: how `sdiv`,
`udiv`, `srem` and `urem` are lowered at `i128` (pmatos/funk#22): a call of a System
V routine of the runtime helper, with the operands in `%rsi:%rdi` and
`%rcx:%rdx` and the result in `%rdx:%rax`
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`), and the
helper once at the end of the module's assembly, under local symbols, when
a function calls it
(`docs/decisions/x86-64-backend-lowering.md#division-at-i128`)."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from x86_64_it_a_common import assembly, contains


def lowered(funcs: String) raises -> String:
    """The assembly of the module of the functions `funcs`."""
    return assembly(String(funcs, "\nlocs {\n  @0 = unknown\n}\n"))


def divides(name: String, ty: String, op: String) -> String:
    """`@NAME(%a: TY, %b: TY) -> TY` with the one op `OP %a, %b`, whose
    result is `%r`."""
    return String(
        "func @",
        name,
        "(%a: ",
        ty,
        ", %b: ",
        ty,
        ") -> ",
        ty,
        " {\n^entry:\n  %r: ",
        ty,
        " = ",
        op,
        " %a, %b @0\n  ret %r @0\n}\n",
    )


def routines() -> List[String]:
    """The labels that the helper defines, in order."""
    return [
        "__funk_rt_udivmod128:",
        "__funk_rt_udiv128:",
        "__funk_rt_urem128:",
        "__funk_rt_sdiv128:",
        "__funk_rt_srem128:",
        "__funk_rt_magnitudes:",
    ]


def position(asm: String, needle: String) raises -> Int:
    """Where `needle` first is in `asm`, or fails the test."""
    if case .Some(at) = asm.find(needle):
        return at
    raise Error(String(needle, " not in\n", asm))


def test_each_op_calls_its_routine_with_the_operands_in_system_v_registers() raises:
    """Each op loads `%a` (at `-16(%rbp)` and `-8(%rbp)`) into `%rdi` and
    `%rsi`, `%b` (at `-32(%rbp)` and `-24(%rbp)`) into `%rdx` and `%rcx`,
    calls its routine, and stores `%rax` and `%rdx` into `%r`, the same
    with `exact` as without."""
    var ops: List[Tuple[String, String]] = [
        ("sdiv", "__funk_rt_sdiv128"),
        ("sdiv exact", "__funk_rt_sdiv128"),
        ("udiv", "__funk_rt_udiv128"),
        ("udiv exact", "__funk_rt_udiv128"),
        ("srem", "__funk_rt_srem128"),
        ("urem", "__funk_rt_urem128"),
    ]
    for o in ops:
        var asm = lowered(divides("f", "i128", o[0]))
        var want = String(
            "\t# %r: i128 = ",
            o[0],
            " %a, %b @0\n",
            "\tmovq\t-16(%rbp), %rdi\n",
            "\tmovq\t-8(%rbp), %rsi\n",
            "\tmovq\t-32(%rbp), %rdx\n",
            "\tmovq\t-24(%rbp), %rcx\n",
            "\tcall\t",
            o[1],
            "\n",
            "\tmovq\t%rax, -48(%rbp)\n",
            "\tmovq\t%rdx, -40(%rbp)\n",
            "\t# ret %r @0\n",
        )
        contains(asm, want)


def test_the_helper_follows_the_functions_once() raises:
    """The helper comes once, after every function and before the note on
    the stack, however many functions divide at `i128`; none of its
    symbols is global."""
    var funcs = String(
        divides("q", "i128", "sdiv"),
        divides("m", "i64", "urem"),
        divides("r", "i128", "urem"),
        divides("e", "i128", "udiv exact"),
    )
    var asm = lowered(funcs)
    for label in routines():
        assert_equal(asm.count(String("\n", label, "\n")), 1, label)
    var helper = position(asm, "\n__funk_rt_udivmod128:\n")
    var last = position(asm, "\ne:\n")
    var note = position(asm, ".note.GNU-stack")
    assert_true(last < helper and helper < note, asm)
    assert_false(".globl\t__funk_rt" in asm, asm)
    assert_equal(asm.count("\t.local\t"), 4, asm)


def test_a_module_that_does_not_divide_at_i128_has_no_helper() raises:
    """A module with no division at `i128` gets no helper, whatever else it
    divides."""
    var funcs = String()
    var types = ["i1", "i8", "i16", "i32", "i64"]
    var ops = ["sdiv", "udiv", "srem", "urem"]
    for k in range(len(types)):
        for j in range(len(ops)):
            funcs += divides(String("f", k, "_", j), types[k], ops[j])
    funcs += (
        "func @wide(%a: i128, %b: i128) -> i128 {\n^entry:\n  %r: i128 = mul"
        " %a, %b @0\n  ret %r @0\n}\n"
    )
    var asm = lowered(funcs)
    assert_false("__funk_rt" in asm, asm)


def test_a_function_named_as_a_routine_keeps_a_symbol_of_its_own() raises:
    """A function named as a routine of the helper has the symbol that
    `abi::symbol` gives a name that starts with `_`, so the call of the
    routine and the helper's own label stay the helper's."""
    var funcs = String(
        divides("__funk_rt_sdiv128", "i128", "sdiv"),
        "func @call(%a: i128, %b: i128) -> i128 {\n^entry:\n  ",
        "%r: i128 = call @__funk_rt_sdiv128 %a, %b @0\n  ret %r @0\n}\n",
    )
    var asm = lowered(funcs)
    var sym = "__funk_sym_5f5f66756e6b5f72745f73646976313238"
    assert_true(String("\t.local\t", sym, "\n") in asm, asm)
    assert_equal(asm.count(String("\n", sym, ":\n")), 1, asm)
    assert_equal(asm.count("\n__funk_rt_sdiv128:\n"), 1, asm)
    assert_equal(asm.count("\tcall\t__funk_rt_sdiv128\n"), 1)
    assert_equal(asm.count(String("\tcall\t", sym, "\n")), 1)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
