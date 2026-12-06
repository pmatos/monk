"""The port of funk's `crates/funk-x86-64/tests/compile.rs`: what `compile`
gives for a module: the assembly of the object file and of the entry point,
or a diagnostic for each part it cannot lower."""

from std.testing import TestSuite, assert_equal, assert_false, assert_true

from monk_ir.ir.location import LocRef
from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_x86_64.files import write_file
from monk_x86_64.program import compile
from common import parse_ok
from x86_64_common import compiled, shown
from x86_64_run import built, fresh_dir, run

comptime FLAG = (
    'func @flag(%x: i1) -> i1 {\n^entry:\n  ret %x @0\n}\n\nfunc export @"a'
    ' b"() {\n^entry:\n  ret @0\n}\n\nlocs {\n  @0 = unknown\n}\n'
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


def test_only_exported_functions_have_global_symbols() raises:
    var p = compiled(module(FLAG))
    var lines = [
        "\t.local\tflag\n",
        "\t.type\tflag, @function\n",
        "\t.globl\t__funk_sym_612062\n",
        '\t.section\t.note.GNU-stack,"",@progbits\n',
    ]
    for line in lines:
        assert_true(line in p.module, String(repr(line), " not in\n", p.module))
    assert_false("__funk_start" in p.module)
    assert_true("\t.globl\t__funk_start\n" in p.entry)
    assert_true("\tcall\t__funk_sym_612062\n" in p.entry)
    assert_true("\tcall\t__funk_cli_target_0\n" in p.entry)
    assert_true("__funk_cli_target_0, flag" in p.entry_bindings)
    assert_false("__funk_cli_target_" in p.module)


def test_a_c_caller_can_define_a_private_function_name() raises:
    var m = module(
        "func @inside() -> i32 {\n^e:\n  %x: i32 = const 7 @0\n  ret %x"
        " @0\n}\n\nfunc export @outside() -> i32 {\n^e:\n  %r: i32 = call"
        " @inside @0\n  ret %r @0\n}\n\nlocs {\n  @0 = unknown\n}\n"
    )
    var dir = fresh_dir("function-linkage")
    var output = built(m, String(dir, "/module"))
    var source = String(dir, "/host.c")
    write_file(
        source,
        (
            "extern int outside(void);\nint inside(void) { return 19; }\nint"
            " main(void) { return outside() == 7 && inside() == 19 ? 0 : 1; }\n"
        ),
    )
    var host = String(dir, "/host")
    var linked = run("gcc", ["-o", host, source, output.object])
    assert_equal(linked.status, 0, linked.stderr)
    var called = run(host, [])
    assert_equal(called.status, 0, called.stderr)
    for name in ["@inside", "@outside"]:
        var result = run(output.executable, [name])
        assert_equal(result.status, 0, result.stderr)
        assert_equal(result.stdout, '{"values":["7"]}\n')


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


def test_a_declared_variadic_call_uses_the_c_symbol_and_one_vector_register() raises:
    var m = module(
        "extern @printf(%fmt: ptr, ...) -> i32 {\n}\n\n"
        "func @f(%fmt: ptr, %v: f64) -> i32 {\n^e:\n"
        "  %r: i32 = call @printf %fmt, %v @0\n  ret %r @0\n}\n\n"
        "locs {\n  @0 = unknown\n}\n"
    )
    var assembly = compiled(m).module
    assert_true("\tmovl\t$1, %eax\n\tcall\tprintf\n" in assembly, assembly)


def test_a_declaration_is_called_by_its_own_c_name() raises:
    var m = module(
        "extern @_exit(%c: i32) {\n}\n\n"
        "func @f(%c: i32) {\n^e:\n  call @_exit %c @0\n  ret @0\n}\n\n"
        "locs {\n  @0 = unknown\n}\n"
    )
    var assembly = compiled(m).module
    assert_true("\tcall\t_exit\n" in assembly, assembly)


def test_a_declaration_that_no_c_symbol_spells_is_reported_at_the_call() raises:
    var m = module(
        'extern @"a b"() {\n}\n\n'
        'func @f() {\n^e:\n  call @"a b" @0\n  ret @0\n}\n\n'
        "locs {\n  @0 = unknown\n}\n"
    )
    var ds = compile_err(m)
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].op == Optional[Int](0), shown(ds))
    assert_equal(
        ds[0].message,
        (
            'the backend cannot name the C symbol of external declaration @"a'
            ' b": it is not a word, or it starts with __funk'
        ),
    )


def test_inline_assembly_reports_the_operation_and_source_location() raises:
    var m = module(
        'target "host"\nfunc @f() {\n^entry:\n  asm "host" "" "" clobbers()'
        ' effects() @9\n  ret @9\n}\nlocs {\n  @9 = "target.c":3:5 to 3:9\n}\n'
    )
    var ds = compile_err(m)
    assert_equal(len(ds), 1, shown(ds))
    assert_equal(
        ds[0].message, "the x86-64 backend cannot lower the op asm yet"
    )
    assert_true(ds[0].func == Optional[String]("f"), shown(ds))
    assert_true(ds[0].block == Optional[String]("entry"), shown(ds))
    assert_true(ds[0].op == Optional[Int](0), shown(ds))
    assert_true(ds[0].loc == Optional[LocRef](LocRef(9)), shown(ds))


def test_the_address_of_a_declaration_no_c_symbol_spells_is_reported() raises:
    var m = module(
        'extern @"a b"() {\n}\n\n'
        'func @f() -> ptr {\n^e:\n  %p: ptr = funcaddr @"a b" @0\n'
        "  ret %p @0\n}\n\n"
        "locs {\n  @0 = unknown\n}\n"
    )
    var ds = compile_err(m)
    assert_equal(len(ds), 1, shown(ds))
    assert_true(ds[0].func == String("f"), shown(ds))
    assert_true(ds[0].op == Optional[Int](0), shown(ds))
    assert_equal(
        ds[0].message,
        (
            'the backend cannot name the C symbol of external declaration @"a'
            ' b": it is not a word, or it starts with __funk'
        ),
    )


def test_a_scripted_build_gives_a_declaration_its_stub_address() raises:
    var m = module(
        'extern @abs(%x: i32) -> i32 {\n}\n\nextern @"a b"() {\n}\n\n'
        "func @f() -> ptr, ptr {\n^e:\n  %p: ptr = funcaddr @abs @0\n"
        '  %q: ptr = funcaddr @"a b" @0\n  ret %p, %q @0\n}\n\n'
        "locs {\n  @0 = unknown\n}\n"
    )
    var program = compile(m, scripted=True)
    var stubs: List[String] = [
        "__monk_world_call_616273",
        "__monk_world_call_612062",
    ]
    for stub in stubs:
        assert_true(
            String("\tleaq\t", stub, "(%rip), %rax\n") in program.module
        )
        assert_true(String("\t.quad\t", stub, "\n") in program.entry, stub)
    assert_false("GOTPCREL" in program.module)
    assert_false("\t.quad\tabs\n" in program.entry)


def test_a_scripted_variadic_address_dispatches_on_the_site_types() raises:
    var m = module(
        "extern @vsum(%n: i32, ...) -> i64 {\n}\n\n"
        "func @f(%x: i64) -> i64 {\n^e:\n  %p: ptr = funcaddr @vsum @0\n"
        "  %n: i32 = const 1 @0\n"
        "  %r: i64 = call_indirect params(i32, i64) results(i64) %p, %n, %x"
        " @0\n  ret %r @0\n}\n\n"
        "locs {\n  @0 = unknown\n}\n"
    )
    var program = compile(m, scripted=True)
    var canonical = "__monk_world_addr_7673756d"
    assert_true(
        String("\tleaq\t", canonical, "(%rip), %rax\n") in program.module
    )
    assert_true(String("\t.quad\t", canonical, "\n") in program.entry)
    assert_true(
        "\tcall\t__monk_world_call_7673756d_v693634\n" in program.module
    )
    assert_false("vsum@GOTPCREL" in program.module)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
