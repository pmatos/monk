"""Reading the symbols that an object file uses but does not define: the
port of funk's `elf.rs`.

`monk build` links a program with the C library when the module's object
file references a symbol it does not define, and links it alone otherwise.
This module reads the symbol table of the object that `as` wrote: an ELF64
little-endian relocatable file.
"""

comptime SHT_SYMTAB: UInt32 = 2
"""The section type of a symbol table."""

comptime SYM_SIZE: UInt64 = 24
"""The bytes of one entry of a symbol table."""

comptime SH_SIZE: UInt64 = 0x40
"""The bytes of a section header."""


def undefined_symbols(object: Span[Byte, _]) raises -> List[String]:
    """The names of the symbols that the ELF64 object file `object`
    references but does not define, in the order of its symbol table. An
    object that is not ELF64 little-endian, or whose headers point outside
    it, is an error."""
    if not is_elf64_le(object):
        raise Error("the object file is not ELF64 little-endian")
    var shnum = UInt64(half(object, 0x3C))
    var names = List[String]()
    for i in range(shnum):
        var sh = section(object, i)
        if word(object, sh + 4) != SHT_SYMTAB:
            continue
        var symbols = contents(object, sh)
        var strtab = UInt64(word(object, sh + 0x28))
        var strings = contents(object, section(object, strtab))
        var count = symbols[1] // SYM_SIZE
        for k in range(UInt64(1), count):
            var sym = symbols[0] + k * SYM_SIZE
            if half(object, sym + 6) != 0:
                continue
            var name = UInt64(word(object, sym))
            if name > strings[1]:
                raise truncated()
            var at = Int(strings[0] + name)
            var stop = Int(strings[0] + strings[1])
            var end = at
            while end < stop and object[end] != 0:
                end += 1
            if end == stop:
                raise truncated()
            if end > at:
                names.append(String(from_utf8_lossy=object[at:end]))
    return names^


def is_elf64_le(object: Span[Byte, _]) -> Bool:
    """Whether `object` starts with the identification of an ELF64
    little-endian file."""
    if len(object) < 6:
        return False
    var magic: List[Byte] = [0x7F, 0x45, 0x4C, 0x46, 2, 1]
    for i in range(6):
        if object[i] != magic[i]:
            return False
    return True


def section(object: Span[Byte, _], index: UInt64) raises -> UInt64:
    """The offset of the header of the `index`-th section of `object`,
    which lies whole within it."""
    var shoff = xword(object, 0x28)
    var shentsize = UInt64(half(object, 0x3A))
    var product = index * shentsize
    if shoff > UInt64.max - product:
        raise truncated()
    var at = product + shoff
    check(object, at, SH_SIZE)
    return at


def contents(object: Span[Byte, _], sh: UInt64) raises -> Tuple[UInt64, UInt64]:
    """The offset and size of the bytes of `object` that the section header
    at `sh` points to, which lie whole within it."""
    var offset = xword(object, sh + 0x18)
    var size = xword(object, sh + 0x20)
    check(object, offset, size)
    return (offset, size)


def truncated() -> Error:
    """The error of an object file whose headers point outside it."""
    return Error("the object file is truncated or malformed")


def check(object: Span[Byte, _], offset: UInt64, size: UInt64) raises:
    """Raises unless the `size` bytes at `offset` lie within `object`."""
    if offset > UInt64.max - size or offset + size > UInt64(len(object)):
        raise truncated()


def le(object: Span[Byte, _], at: UInt64, n: UInt64) raises -> UInt64:
    """The `n`-byte little-endian number at `at` in `object`."""
    check(object, at, n)
    var value: UInt64 = 0
    for k in range(n):
        value |= UInt64(object[Int(at + k)]) << (8 * k)
    return value


def half(object: Span[Byte, _], at: UInt64) raises -> UInt16:
    """The 16-bit little-endian number at `at`."""
    return UInt16(le(object, at, 2))


def word(object: Span[Byte, _], at: UInt64) raises -> UInt32:
    """The 32-bit little-endian number at `at`."""
    return UInt32(le(object, at, 4))


def xword(object: Span[Byte, _], at: UInt64) raises -> UInt64:
    """The 64-bit little-endian number at `at`."""
    return le(object, at, 8)
