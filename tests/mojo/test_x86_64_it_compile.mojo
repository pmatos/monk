"""The port of funk's `crates/funk-x86-64/tests/compile.rs`: what `compile`
gives for a module: the assembly of the object file and of the entry point,
or a diagnostic for each part it cannot lower."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_common import compiled, shown

comptime FLAG = (
    'func @flag(%x: i1) -> i1 {\n^entry:\n  ret %x @0\n}\n\nfunc @"a b"()'
    " {\n^entry:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
)
"""A module of an `i1` function and one whose name needs a symbol of its
own."""


def module(text: String) raises -> Module:
    """The module of the core text `text`, or fails the test."""
    return parse_ok(text)


def compile_err(m: Module) raises -> List[Diagnostic]:
    """The diagnostics that `compile` raises for `m`, or fails the test if
    it lowers `m`."""
    try:
        _ = compile(m)
    except ds:
        return ds^
    raise Error("compile lowered a module it must reject")


def test_every_function_is_a_global_symbol_of_the_object_file() raises:
    var p = compiled(module(FLAG))
    var lines = [
        "\t.globl\tflag\n",
        "\t.type\tflag, @function\n",
        "\t.globl\t__funk_sym_612062\n",
        '\t.section\t.note.GNU-stack,"",@progbits\n',
    ]
    for line in lines:
        assert_true(line in p.module, String(repr(line), " not in\n", p.module))
    assert_false("__funk_start" in p.module)
    assert_true("\t.globl\t__funk_start\n" in p.entry)
    assert_true("\tcall\t__funk_sym_612062\n" in p.entry)


def test_an_i1_result_is_returned_as_zero_or_one() raises:
    var p = compiled(module(FLAG))
    var ret = "\tmovq\t-8(%rbp), %rax\n\tandl\t$1, %eax\n\tleave\n\tret\n"
    assert_true(ret in p.module, p.module)


def test_an_op_without_a_lowering_is_reported_at_the_op() raises:
    var m = module(FLAG)
    match m.items[0]:
        case .func(ref f):
            f.body.blocks[0].ops[0].name = "toy.ret"
            f.body.blocks[0].ops[0].loc = LocRef(0)
        case _:
            raise Error("the first item is not a function")
    var ds = compile_err(m)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(
        ds[0].message,
        "the x86-64 backend lowers no op of the dialect toy, such as toy.ret",
    )
    assert_true(ds[0].func == Optional[String]("flag"), shown(ds))
    assert_true(ds[0].block == Optional[String]("entry"), shown(ds))
    assert_true(ds[0].op == Optional[Int](0), shown(ds))
    assert_true(ds[0].loc == Optional[LocRef](LocRef(0)), shown(ds))


def test_a_declared_call_reports_the_missing_native_abi_at_the_op() raises:
    var m = module(
        "extern @printf(%fmt: ptr, ...) -> i32 {\n}\n\n"
        "func @f(%fmt: ptr, %v: f64) -> i32 {\n^e:\n"
        "  %r: i32 = call @printf %fmt, %v @0\n  ret %r @0\n}\n\n"
        "locs {\n  @0 = unknown\n}\n"
    )
    var ds = compile_err(m)
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].func == String("f"), shown(ds))
    assert_true(ds[0].op == Optional[Int](0), shown(ds))
    assert_true(ds[0].loc == Optional(LocRef(0)), shown(ds))
    assert_equal(
        ds[0].message,
        "the backend cannot lower a call to external declaration @printf",
    )


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
