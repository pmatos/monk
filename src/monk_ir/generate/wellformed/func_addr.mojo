"""Addresses of functions that the text writes and reads back, whether or
not validation accepts them (#235): `funcaddr` of a function of the module
or of a symbol that names none, with a pointer result of memory 0 or of any
other memory, in blocks at any depth, of the module's functions and of its
nested modules'. The port of funk's `generate/wellformed/func_addr.rs`.
"""

from monk_ir.dialects.core.types import MAX_MEMORY
from monk_ir.generate.draw import pick, symbol
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.field_addr import place
from monk_ir.generate.wellformed.shaper import Shaper
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Op
from monk_ir.ir.module import Func


def add_func_addrs(mut s: Shaper, mut rng: Rng, mut f: Func):
    """Adds one or two `funcaddr` ops to blocks of `f` at any depth; `f`
    must have a block."""
    for _ in range(Int(1 + rng.below(2))):
        var op = func_addr(s, rng)
        place(rng, f.body, op^)


def func_addr(mut s: Shaper, mut rng: Rng) -> Op:
    """`funcaddr` of a function of the table three times in four when it
    has one, else of any symbol, with a pointer result of memory 0 three
    times in four and of any other memory otherwise."""
    var func: String
    if len(s.symbols) > 0 and not rng.one_in(4):
        func = s.symbols[pick(rng, len(s.symbols))]
    else:
        func = symbol(rng)
    var k = rng.below(4)
    var n: UInt32
    if k <= 2:
        n = 0
    elif rng.one_in(2):
        n = 1 + UInt32(rng.below(3))
    else:
        n = MAX_MEMORY
    var op = Op("funcaddr", s.loc(rng)).attr(Attr.sym(func^))
    op.results.append(s.define_pointer(rng, n))
    return op^
