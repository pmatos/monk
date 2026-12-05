"""Assembling and linking a module into an object file and an executable:
the port of funk's `lib.rs`'s `BuildError`, `Outputs`, `build` and
`build_program`.

`build` assembles the module for embedding, adds executable-only bindings
for private functions when needed, and links the module and entry with `ld`
(`docs/decisions/rust-ir-and-tools-monk.md#monk-build`), with the host's C
library only when the module's object file needs it
(`docs/decisions/x86-64-backend.md#linking-with-the-host-c-library`).
"""

from std.pathlib import Path

from monk_ir.ir.module import Module
from monk_ir.verify.diagnostic import Diagnostic
from monk_sys.libc import os_error, rename, unlink

from monk_x86_64.elf import undefined_symbols
from monk_x86_64.entry.entry import LIBC
from monk_x86_64.files import read_file, write_file
from monk_x86_64.paths import parent_or_dot
from monk_x86_64.program import Program, compile, object_path
from monk_x86_64.tools import TempDir, assemble, link


__union BuildError(Copyable, Movable):
    """Why a module was not built."""

    case unsupported(List[Diagnostic])
    """The backend cannot lower these parts of the module."""
    case tool(String)
    """The assembler or the linker could not run, failed or printed
    something."""
    case io(String)
    """A file or directory could not be created, written or moved into
    place."""


@fieldwise_init
struct Outputs(Copyable, Equatable, Movable):
    """The files that `build` writes."""

    var object: String
    """The object file of the module's functions: the executable's path
    with `.o` added."""
    var executable: String
    """The executable."""


def build(
    m: Module,
    exe: String,
    scripted: Bool = False,
    observer: Optional[String] = None,
    provenance: Bool = False,
) raises BuildError -> Outputs:
    """Compiles `m`, which must be valid, then writes its object file and
    the executable `exe` with its entry point, as `build_program` does.
    Provenance needs a scripted build with an observer that tracks it."""
    if provenance and not (scripted and observer):
        raise BuildError.tool(
            "pointer provenance needs a scripted build with an observer"
        )
    var program: Program
    try:
        program = compile(m, scripted, Bool(observer), provenance)
    except ds:
        raise BuildError.unsupported(ds^)
    return build_program(program, exe, observer)


def build_program(
    program: Program, exe: String, observer: Optional[String] = None
) raises BuildError -> Outputs:
    """Assembles `program`, then writes its object file and the executable
    `exe`, linking the entry against a copy with private function bindings
    when its wrappers need them.

    When the object file references a symbol that it does not define, the
    executable links with the host's C library. A test observer also uses
    that library and links only into the executable. Otherwise the executable
    is static and links nothing else
    (`docs/decisions/x86-64-backend.md#linking-with-the-host-c-library`).

    Every file is first written to a temporary directory next to `exe`.
    The object file and then the executable are moved into place only once
    both are built, so a build that fails leaves both paths as they were.
    The one exception: if the executable cannot be moved into place, the
    new object file is removed again."""
    var object = String(object_path(Path(exe)))
    var tmp: TempDir
    try:
        tmp = TempDir.new_in(parent_or_dot(exe))
    except e:
        raise BuildError.io(String(e))
    var module_s = tmp.join("module.s")
    var entry_s = tmp.join("entry.s")
    var entry_o = tmp.join("entry.o")
    var built_o = tmp.join("out.o")
    var built_exe = tmp.join("out")
    write(module_s, program.module)
    try:
        assemble(module_s, built_o)
    except e:
        raise BuildError.tool(String(e))
    var built: List[Byte]
    try:
        built = read_file(built_o)
    except e:
        raise BuildError.io(String("cannot read ", built_o, ": ", e))
    var libc: Bool
    try:
        libc = len(undefined_symbols(built)) > 0 or Bool(observer)
    except e:
        raise BuildError.tool(String(e))
    var executable_module = built_o.copy()
    if program.entry_bindings.byte_length() > 0:
        # Keep local functions local in the embedding object. Only the CLI's
        # copy provides the private names used by its entry wrappers.
        executable_module = tmp.join("run-module.o")
        var bindings_s = tmp.join("entry-bindings.s")
        write(bindings_s, program.entry_bindings)
        try:
            assemble(module_s, executable_module, bindings_s)
        except e:
            raise BuildError.tool(String(e))
    if libc:
        write(entry_s, String(LIBC, program.entry))
    else:
        write(entry_s, program.entry)
    try:
        assemble(entry_s, entry_o)
        var objects: List[String] = [executable_module, entry_o]
        if observer:
            objects.append(observer.value())
        link(objects, built_exe, libc)
    except e:
        raise BuildError.tool(String(e))
    place(built_o, object)
    try:
        place(built_exe, exe)
    except e:
        _ = unlink(object)
        raise e^
    tmp^.close()
    return Outputs(object, exe)


def write(path: String, text: String) raises BuildError:
    """Writes `text` to `path`, or fails the build with an I/O error."""
    try:
        write_file(path, text)
    except e:
        raise BuildError.io(String("cannot write ", path, ": ", e))


def place(src: String, dst: String) raises BuildError:
    """Moves the built file `src` to `dst`, or fails the build with an
    I/O error."""
    var e = rename(src, dst)
    if e != 0:
        raise BuildError.io(String("cannot write ", dst, ": ", os_error(e)))
