"""Globals that the text writes and reads back, whether or not validation
accepts them (ADR-2026-11-09-1546, spelled as ADR-2026-11-19-0124 says):
every number but a unit's from 0 to `2^64 - 1`, any natural number as a
unit, `const` and `export` or not, and the address of the global itself or
of any other symbol. The port of funk's `generate/wellformed/global.rs`;
`global` is a word of Mojo's, so the module is `globals`.
"""

from monk_ir.generate.draw import symbol
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.aggregate import number
from monk_ir.ir.globals import EXPORTED, AddrPiece, Global, InitPiece
from monk_ir.ir.int import Integer, Nat
from monk_ir.ir.module import Item


def global_item(mut rng: Rng) -> Item:
    """A global of any memory, size and alignment, with up to three pieces
    (funk's `global`)."""
    var name = symbol(rng)
    var memory = number(rng)
    var size = number(rng)
    var align = number(rng)
    var g = Global(name, memory, size, align)
    g.constant = rng.one_in(2)
    if rng.one_in(2):
        g.linkage = EXPORTED
    for _ in range(Int(rng.below(4))):
        var k = rng.below(3)
        if k == 0:
            var units = List[Integer]()
            for _ in range(Int(rng.below(4))):
                if rng.below(4) == 0:
                    units.append(
                        Integer.from_nat(False, Nat.pow2(64 + rng.below(80)))
                    )
                else:
                    units.append(Integer.from_i128(Int128(rng.below(256))))
            g.init.append(InitPiece.units(units^))
        elif k == 1:
            g.init.append(InitPiece.zeros(number(rng)))
        else:
            var target: String
            if rng.one_in(2):
                target = name
            else:
                target = symbol(rng)
            var offset = number(rng)
            g.init.append(InitPiece.addr(AddrPiece(target^, offset)))
    return Item.global_(g^)
