"""The registers of the System V AMD64 calling convention that carry
arguments and results: the constants of funk's `abi.rs`, kept in a file of
their own so that `layout` and `results` read them without importing the
emitters that use both.
"""

from monk_x86_64.asm import Reg


def arg_regs() -> List[Reg]:
    """The registers that carry the first six integer arguments, in order."""
    return [Reg.Rdi, Reg.Rsi, Reg.Rdx, Reg.Rcx, Reg.R8, Reg.R9]


comptime RESULT_REG = Reg.Rax
"""The register that carries an integer result, or the low half of an
`i128` result; `results` says where the others go."""
