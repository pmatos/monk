"""Function allocations from the linked ELF, including real pointer relocations."""

import platform
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from ends import Alloc, End
from native_ends import Global
from native_symbols import Executable
from refine import FAILED, PASSED, RETURN, Outcome, Returned, refines
from sets import member

NEEDS_IMPORTS = unittest.skipUnless(
    all(shutil.which(tool) for tool in ("readelf", "objcopy")),
    "needs GNU readelf and objcopy",
)
LIBC = [
    Path(d, "libc.so") for d in ("/usr/lib", "/usr/lib64", "/usr/lib/x86_64-linux-gnu")
]


@unittest.skipUnless(
    platform.system() == "Linux"
    and platform.machine() == "x86_64"
    and all(shutil.which(tool) for tool in ("as", "ld", "nm")),
    "needs GNU binutils on x86-64 Linux",
)
class LinkedFunctions(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def assemble(self, name, text):
        obj = self.root / name
        subprocess.run(
            ["as", "--64", "-o", obj], input=text.encode(), check=True, timeout=10
        )
        return obj

    def build(self, second="__funk_sym_+3", entry_definition="", module_definition=""):
        exe = self.root / "module"
        obj = self.assemble(
            "module.o",
            f"""\
.text
.type first, @function
first: ret
.type __funk_sym_, @function
__funk_sym_: ret
.globl __funk_sym_636166c3a9
.type __funk_sym_636166c3a9, @function
__funk_sym_636166c3a9: ret
.type __funk_rt_helper, @function
__funk_rt_helper: ret
{module_definition}
.globl __funk_cli_alias
.set __funk_cli_alias, first
.data
.globl observation
observation: .quad table
table: .quad first, {second}
""",
        )
        # A separate entry object writes the relocated bytes for the judge.
        entry = self.assemble(
            "entry.o",
            f"""\
.text
.type foreign, @function
foreign: ret
{entry_definition}
.globl _start
_start:
    mov $1, %eax
    mov $1, %edi
    lea observation(%rip), %rsi
    mov $24, %edx
    syscall
    mov $60, %eax
    xor %edi, %edi
    syscall
""",
        )
        subprocess.run(["ld", "-o", exe, obj, entry], check=True, timeout=10)
        return Executable(exe)

    def judge_table(self, second):
        exe = self.build(second)
        data = subprocess.check_output([exe.path], timeout=10)
        address = str(int.from_bytes(data[:8], "little"))
        units = tuple(
            f"frag(0, ptr({alloc}, {offset}), {i})"
            for alloc, offset in ((1, 0), (2, 3))
            for i in range(8)
        )
        source = End(
            memory=(
                Alloc(0, 0, "global", 1, 16, True, units),
                Alloc(0, 1, "function", 1, 0, True),
                Alloc(0, 2, "function", 1, 0, True),
            )
        )
        native = Returned(
            (address,), (Global("@table", 0, int(address), data[8:]),), exe
        )
        return refines(Outcome(RETURN, ("ptr(0, 0)",), end=source), native, ("ptr",))

    def test_native_table_relocations_preserve_kind_offset_and_bijection(self):
        self.assertEqual(self.judge_table("__funk_sym_+3").status, PASSED)
        for wrong in ("table+3", "first+3", "__funk_rt_helper+3"):
            with self.subTest(wrong=wrong):
                self.assertEqual(self.judge_table(wrong).status, FAILED)

    def test_exported_data_uses_its_object_binding_and_actual_linked_address(self):
        # The quoted name is "a b". Two objects can share an address,
        # including a private one immediately before the public one.
        defs = """
.data
.type local, @object
local:
.globl __funk_sym_612062
.type __funk_sym_612062, @object
__funk_sym_612062: .byte 7
"""
        exe = self.build(module_definition=defs)
        exported = exe.exported
        self.assertEqual(set(exported), {"__funk_sym_612062"})
        address = exported["__funk_sym_612062"]
        a = Global("@local", 0, address, b"")
        b = Global('@"a b"', 0, address, bytes([7]))
        source = End(
            memory=(Alloc(0, 0, "global", 1, 1, True, ("0x07",)),),
            globals=(('@"a b"', (0, 0)),),
        )
        verdict = refines(
            Outcome(RETURN, (), end=source), Returned((), (a, b), exe), ()
        )
        self.assertEqual(verdict.status, PASSED, verdict)
        missing = refines(Outcome(RETURN, (), end=source), Returned((), (a,), exe), ())
        self.assertIn("omits exported symbol", missing.why)
        wrong_base = Global(b.name, 0, address + 1, b.units)
        self.assertIn("disagrees", exe.globals((wrong_base,)))
        extra = refines(Outcome(RETURN, ()), Returned((), (a, b), exe), ())
        self.assertIn('extra exported global @"a b"', extra.why)
        self.assertIn(
            "omits exported symbol",
            refines(Outcome(RETURN, ()), Returned((), (), exe), ()).why,
        )
        # Rebuild with the binding alone changed on both object and executable.
        private = self.build(module_definition=defs.replace(".globl", ".local"))
        missing = refines(
            Outcome(RETURN, (), end=source), Returned((), (a, b), private), ()
        )
        self.assertIn('does not report exported global @"a b"', missing.why)

    def test_function_bases_are_lazy_and_shared_across_returns(self):
        exe = self.build()
        with patch(
            "native_symbols.subprocess.check_output", wraps=subprocess.check_output
        ) as nm:
            scalar = Returned(("1",), (), exe)
            self.assertEqual(
                refines(Outcome(RETURN, ("1",)), scalar, ("i8",)).status, PASSED
            )
            self.assertEqual(nm.call_count, 1)  # module data bindings
            observed = exe.functions
            self.assertIsInstance(observed, tuple, observed)
            functions = {f.name: f.address for f in observed}
            self.assertEqual(
                set(functions), {"first", "__funk_sym_", "__funk_sym_636166c3a9"}
            )
            end = End(memory=(Alloc(0, 7, "function", 1, 0, True),))
            for offset in (-257, 4096, 2**63 - 1, -(2**63)):
                value = (functions["first"] + offset + 2**63) % 2**64 - 2**63
                ref = Outcome(RETURN, (f"ptr(7, {offset})",), end=end)
                self.assertEqual(
                    refines(ref, scalar.with_values((str(value),)), ("ptr",)).status,
                    PASSED,
                )
            self.assertEqual(nm.call_count, 2)

    def test_missing_and_ambiguous_linked_functions_are_reported(self):
        exe = self.build(entry_definition=".type first, @function\nfirst: ret")
        self.assertIn("multiple function definitions for first", exe.functions)
        exe = self.build(
            module_definition=".set duplicate, first\n.type duplicate, @function"
        )
        self.assertIn("shares a base", exe.functions)
        exe = self.build()
        self.assemble("module.o", ".text\n.type absent, @function\nabsent: ret\n")
        self.assertIn("no definition for absent", exe.functions)

    def link_imports(self, text, *others):
        """The function bases of the module `text` linked with `others`, and
        the first address in its `.rodata`, if it has one."""
        exe, rodata = self.root / "module", self.root / "rodata"
        module = self.assemble("module.o", text)
        subprocess.run(
            ["ld", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-o", exe]
            + [module, *others],
            check=True,
            timeout=10,
        )
        subprocess.run(
            ["objcopy", "-O", "binary", "--only-section=.rodata", exe, rodata],
            check=True,
            timeout=10,
        )
        observed = Executable(exe).functions
        self.assertIsInstance(observed, tuple, observed)
        anchor = int.from_bytes(rodata.read_bytes()[:8], "little")
        return {f.name: f.address for f in observed}, anchor

    @NEEDS_IMPORTS
    def test_imported_functions_with_a_canonical_plt_entry_have_its_base(self):
        lib = self.root / "libext.so"
        ext = self.assemble(
            "ext.o",
            ".text\n.globl ext, only\n.type ext, @function\next: ret\n"
            ".type only, @function\nonly: ret\n",
        )
        subprocess.run(["ld", "-shared", "-o", lib, ext], check=True, timeout=10)
        module = (
            ".text\n.type first, @function\nfirst: call only\n"
            ".globl _start\n_start: ret\n.data\ntable: .quad ext, ext+3\n"
        )
        # A read-only absolute reference, as monk build's entry object
        # holds, gives ext a canonical PLT entry. A function that is only
        # called has none.
        functions, anchor = self.link_imports(
            module + ".section .rodata\n.quad ext\n", lib
        )
        self.assertEqual(set(functions), {"first", "ext"})
        self.assertEqual(functions["ext"], anchor)
        # A reference from writable data alone is resolved at load time, so
        # ext has no static base.
        functions, _ = self.link_imports(module + ".section .rodata\n.quad 0\n", lib)
        self.assertEqual(set(functions), {"first"})

    @NEEDS_IMPORTS
    @unittest.skipUnless(any(p.exists() for p in LIBC), "needs libc.so")
    def test_a_libc_function_has_its_versioned_symbol_s_base(self):
        # The references monk build's objects hold: a GOT load, an
        # initializer in writable data and the entry object's anchor.
        functions, anchor = self.link_imports(
            ".text\n.type first, @function\nfirst: movq abs@GOTPCREL(%rip), %rax\n"
            ".globl _start\n_start: ret\n.data\n.quad abs+3\n"
            ".section .rodata\n.quad abs\n",
            "-lc",
        )
        self.assertEqual(set(functions), {"first", "abs"})
        self.assertEqual(functions["abs"], anchor)

    @NEEDS_IMPORTS
    def test_a_declaration_the_executable_defines_is_at_its_definition(self):
        helper = self.assemble(
            "helper.o",
            ".text\n.globl helper\n.type helper, @function\nhelper: ret\n"
            ".data\n.globl object\n.type object, @object\nobject: .quad 0\n",
        )
        functions, anchor = self.link_imports(
            ".text\n.type first, @function\nfirst: ret\n.globl _start\n_start: ret\n"
            ".section .rodata\n.quad helper, object\n",
            helper,
        )
        self.assertEqual(set(functions), {"first", "helper"})
        self.assertEqual(functions["helper"], anchor)

    def test_missing_module_object_fails_the_test_and_names_the_artifact(self):
        exe = self.build()
        (self.root / "module.o").unlink()
        ref = Outcome(
            RETURN,
            ("ptr(1, 0)",),
            end=End(memory=(Alloc(0, 1, "function", 1, 0, True),)),
        )
        result = refines(ref, Returned(("123",), (), exe), ("ptr",))
        self.assertEqual(result.status, FAILED)
        self.assertIn("module.o", result.why)
        # A tool failure stays visible even beside an otherwise valid outcome.
        poison = Outcome(RETURN, ("poison",))
        self.assertEqual(
            member((poison, ref), Returned(("123",), (), exe), ("ptr",)), result
        )
