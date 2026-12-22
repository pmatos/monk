"""Assembly text in GNU `as`'s AT&T syntax
(`docs/decisions/x86-64-backend.md#assembly-and-linking`): the registers
and stack slots that instructions name, and the writer that collects the
lines of a file.

AT&T syntax writes every register with `%`, so a symbol never reads as a
register, whatever its name.
"""

from monk_sys.panic import panic


@fieldwise_init
struct Reg(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """A 64-bit general-purpose register, named at each operand size."""

    var id: Int
    """Which register: its index in `names`."""

    comptime Rax = Reg(0)
    """`%rax`."""
    comptime Rcx = Reg(1)
    """`%rcx`."""
    comptime Rdx = Reg(2)
    """`%rdx`."""
    comptime Rsi = Reg(3)
    """`%rsi`."""
    comptime Rdi = Reg(4)
    """`%rdi`."""
    comptime R8 = Reg(5)
    """`%r8`."""
    comptime R9 = Reg(6)
    """`%r9`."""
    comptime R11 = Reg(7)
    """`%r11`."""
    comptime R10 = Reg(8)
    """`%r10`, which carries no argument: a scratch register beside
    `%r11` when an aggregate passes by value."""

    def names(self) -> List[String]:
        """The register's names at 8, 16, 32 and 64 bits."""
        if self.id == 0:
            return ["%al", "%ax", "%eax", "%rax"]
        if self.id == 1:
            return ["%cl", "%cx", "%ecx", "%rcx"]
        if self.id == 2:
            return ["%dl", "%dx", "%edx", "%rdx"]
        if self.id == 3:
            return ["%sil", "%si", "%esi", "%rsi"]
        if self.id == 4:
            return ["%dil", "%di", "%edi", "%rdi"]
        if self.id == 5:
            return ["%r8b", "%r8w", "%r8d", "%r8"]
        if self.id == 6:
            return ["%r9b", "%r9w", "%r9d", "%r9"]
        if self.id == 7:
            return ["%r11b", "%r11w", "%r11d", "%r11"]
        return ["%r10b", "%r10w", "%r10d", "%r10"]

    def at(self, bits: UInt32) -> String:
        """The register's name at `bits` (8, 16, 32 or 64), with its `%`."""
        var names = self.names()
        if bits == 8:
            return names[0]
        if bits == 16:
            return names[1]
        if bits == 32:
            return names[2]
        if bits == 64:
            return names[3]
        panic(String("no ", bits, "-bit register"))

    def q(self) -> String:
        """The register's 64-bit name."""
        return self.at(64)

    def write_to(self, mut writer: Some[Writer]):
        """Writes the register's 64-bit name."""
        writer.write(self.q())


@fieldwise_init
struct Mem(Copyable, Equatable, ImplicitlyCopyable, Movable, Writable):
    """An 8-byte slot of a frame, addressed from `%rbp`: the operand
    `disp(%rbp)`."""

    var disp: Int32
    """The displacement from `%rbp`."""

    def high(self) -> Mem:
        """The eightbyte just above this one: the high half of an `i128`
        whose low half is here, since a pair holds its low half at the lower
        address
        (`docs/decisions/x86-64-backend-lowering.md#lowering-i128`)."""
        return Mem(self.disp + 8)

    def write_to(self, mut writer: Some[Writer]):
        """Writes `disp(%rbp)`."""
        writer.write(self.disp, "(%rbp)")


struct Asm(Movable):
    """The lines of an assembly file, written in order."""

    var text: String
    """The file's text so far."""

    def __init__(out self):
        """An empty file."""
        self.text = String()

    def ins(mut self, mnemonic: StringSpan, operands: String):
        """An instruction: a mnemonic and its operands, separated by commas."""
        self.text.write("\t", mnemonic, "\t", operands, "\n")

    def ins0(mut self, mnemonic: StringSpan):
        """An instruction with no operands."""
        self.text.write("\t", mnemonic, "\n")

    def directive(mut self, line: String):
        """A directive, such as `.text`, with its arguments."""
        self.text.write("\t", line, "\n")

    def label(mut self, name: StringSpan):
        """A label."""
        self.text.write(name, ":\n")

    def comment(mut self, text: String):
        """A comment line. `text` must not hold a line break."""
        self.text.write("\t# ", text, "\n")

    def raw(mut self, text: StringSpan):
        """Appends text that is already assembly, such as the runtime."""
        self.text += text

    def finish(deinit self) -> String:
        """The file's text."""
        return self.text^


comptime NO_EXEC_STACK = '\t.section\t.note.GNU-stack,"",@progbits\n'
"""The section note that marks a file's code as needing no executable
stack. Without it, `ld` warns and makes the stack executable."""
