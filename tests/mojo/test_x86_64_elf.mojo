"""The tests of funk's `elf.rs`."""

from std.testing import TestSuite, assert_equal, assert_raises, assert_true

from monk_x86_64.elf import undefined_symbols
from monk_x86_64.files import read_file, write_file
from monk_x86_64.tools import TempDir, assemble
from x86_64_run import temp_dir


def undefined_in(source: String) raises -> List[String]:
    """The symbols that the object file that `as` makes of `source`
    references but does not define."""
    var dir = TempDir.new_in(temp_dir())
    var s = dir.join("x.s")
    var o = dir.join("x.o")
    write_file(s, source)
    assemble(s, o)
    var names = undefined_symbols(read_file(o))
    dir^.close()
    return names^


def test_a_call_to_a_symbol_defined_elsewhere_is_undefined() raises:
    var source = (
        "\t.text\n\t.globl\tf\nf:\n\tcall\tputs\n\tcall\tf\n\tcall\t.Ll\n\tleaq\tmemcpy(%rip),"
        " %rax\n.Ll:\tret\n"
    )
    var want: List[String] = ["puts", "memcpy"]
    assert_equal(undefined_in(source), want)


def test_an_object_that_defines_all_it_uses_has_none() raises:
    var source = "\t.text\n\t.globl\tf\nf:\n\tcall\tg\n\tret\ng:\tret\n"
    assert_equal(len(undefined_in(source)), 0)


def test_a_file_that_is_not_an_elf64_object_is_an_error() raises:
    with assert_raises():
        _ = undefined_symbols(List[Byte]())
    var elf32: List[Byte] = [0x7F, 0x45, 0x4C, 0x46, 1, 1]
    with assert_raises():
        _ = undefined_symbols(elf32)
    var header: List[Byte] = [0x7F, 0x45, 0x4C, 0x46, 2, 1]
    header.resize(0x40, 0)
    assert_equal(len(undefined_symbols(header)), 0)
    header[0x28] = 0x40
    header[0x3A] = 0x40
    header[0x3C] = 1
    with assert_raises():
        _ = undefined_symbols(header)
    for i in range(0x28, 0x30):
        header[i] = 0xFF
    with assert_raises():
        _ = undefined_symbols(header)


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
