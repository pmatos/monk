"""Checks of the stages that the program generator adds to each program's
random functions (#47): the run of integer and pointer stack slots, the
global record run and the nested device kernel."""

from std.collections import Dict
from std.testing import TestSuite, assert_equal, assert_true

from monk_ir.dialects.core.types import ptr_type
from monk_ir.generate import global_fields
from monk_ir.generate.memory import MEMORY_FUNCTION
from monk_ir.generate.program import program
from monk_ir.generate.rng import Rng
from monk_ir.ir.attr import Type
from monk_ir.text.chars import print_symbol
from generated import funcs, top_ops


def test_every_program_exercises_integer_and_pointer_stack_slots() raises:
    var widths = List[Type]()
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var found = False
        for f in funcs(p.module):
            if f.name != MEMORY_FUNCTION:
                continue
            found = True
            ref integer = f.params[0].ty
            if integer not in widths:
                widths.append(integer.copy())
            var types = Dict[String, Type]()
            types[f.params[0].name] = integer.copy()
            var allocated = List[String]()
            var loaded = List[Type]()
            var stored = List[Type]()
            var indexed = False
            for op in top_ops(f):
                if op.name == "alloca":
                    allocated.append(op.attrs[1].text())
                elif op.name == "load":
                    loaded.append(op.results[0].ty.copy())
                elif op.name == "store":
                    stored.append(types[op.operands[0]].copy())
                elif op.name == "ptradd":
                    indexed = True
                for d in op.results:
                    types[d.name] = d.ty.copy()
            for element in [integer.copy(), ptr_type(0)]:
                assert_true(element.name in allocated)
                assert_true(element in stored)
                assert_true(element in loaded)
            assert_true(indexed)
        assert_true(found, String("seed ", seed, " has no memory function"))
    assert_true(len(widths) > 1)


def test_global_field_runs_check_initialized_and_written_values() raises:
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var explicit = 0
        var native = 0
        for r in p.runs:
            if r.func == print_symbol(String(global_fields.FUNCTION)):
                if r.expect:
                    explicit += 1
                    match r.expect.value():
                        case .values(v):
                            assert_equal(len(v), 2)
                            assert_true(v[0] != v[1])
                            assert_equal(v[1], r.args[0])
                        case _:
                            raise Error("a global field must return normally")
                elif r.defined:
                    native += 1
        assert_equal(explicit, 1)
        assert_equal(native, 1)


def test_each_seed_runs_a_nested_kernel_at_a_valid_work_item() raises:
    for seed in range(32):
        var rng = Rng(UInt64(seed))
        var p = program(rng)
        var kernels = 0
        for r in p.runs:
            if not r.work_item:
                continue
            kernels += 1
            ref w = r.work_item.value()
            for d in range(3):
                assert_true(w.id[d] < w.group_size[d])
                assert_true(w.group_id[d] < w.num_groups[d])
            var sidecar = p.sidecar()
            assert_true(String("work_item = ", w.toml()) in sidecar, sidecar)
        assert_equal(kernels, 1)
        var found = False
        for device in p.module.nested:
            if device.name != "device":
                continue
            for item in device.items:
                match item:
                    case .func(f):
                        if f.name == "coordinates":
                            found = True
                            assert_equal(len(f.params), 0)
                            assert_equal(len(f.results), 4)
                    case _:
                        pass
        assert_true(found)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
