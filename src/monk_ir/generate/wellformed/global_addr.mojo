"""Addresses of globals that the text writes and reads back, whether or not
validation accepts them (#237): `globaladdr` of a global of the module or of
a symbol that names none, with a pointer result of any memory, in blocks at
any depth, of the module's functions and of its nested modules'. The port of
funk's `generate/wellformed/global_addr.rs`.
"""

from monk_ir.dialects.core.types import MAX_MEMORY
from monk_ir.generate.draw import pick, symbol
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.field_addr import place
from monk_ir.generate.wellformed.shaper import Shaper
from monk_ir.ir.attr import Attr
from monk_ir.ir.body import Op
from monk_ir.ir.module import Func


def add_global_addrs(
    mut s: Shaper, mut rng: Rng, mut f: Func, globals: List[String]
):
    """Adds one or two `globaladdr` ops to blocks of `f` at any depth; `f`
    must have a block."""
    for _ in range(Int(1 + rng.below(2))):
        var op = global_addr(s, rng, globals)
        place(rng, f.body, op^)


def global_addr(mut s: Shaper, mut rng: Rng, globals: List[String]) -> Op:
    """`globaladdr` of a global from `globals` three times in four when
    there is one, else of any symbol, often a function's, with a pointer
    result of memory 0 in one draw of two and of any other memory
    otherwise."""
    var g: String
    if len(globals) > 0 and not rng.one_in(4):
        g = globals[pick(rng, len(globals))]
    elif len(s.symbols) > 0 and rng.one_in(2):
        g = s.symbols[pick(rng, len(s.symbols))]
    else:
        g = symbol(rng)
    var k = rng.below(4)
    var n: UInt32
    if k <= 1:
        n = 0
    elif k == 2:
        n = 1 + UInt32(rng.below(3))
    else:
        n = MAX_MEMORY
    var op = Op("globaladdr", s.loc(rng)).attr(Attr.sym(g^))
    op.results.append(s.define_pointer(rng, n))
    return op^
