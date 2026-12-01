"""Data layouts that the text writes and reads back, whether or not
validation accepts them (ADR-2026-11-12-1821): every number from 0 to
`LIMIT` decodes, and so does either byte order. The port of funk's
`generate/wellformed/layout.rs`.
"""

from monk_ir.generate.rng import Rng
from monk_ir.ir.layout import BIG, LIMIT, LITTLE, MemLayout


def number(mut rng: Rng) -> UInt32:
    """A number of a layout's entry: 0, `LIMIT`, or below 65."""
    var k = rng.below(4)
    if k == 0:
        return 0
    if k == 1:
        return LIMIT
    return UInt32(rng.below(65))


def add(mut rng: Rng, mut layout: List[MemLayout]):
    """Declares one to three memories, in one draw of four, each with any
    numbers that the text can write, so validation may reject the
    layout."""
    if not rng.one_in(4):
        return
    for _ in range(Int(rng.below(3)) + 1):
        var mem = number(rng)
        var unit = number(rng)
        var pointer = number(rng)
        var order = LITTLE if rng.below(2) == 0 else BIG
        var align: Optional[UInt32] = None
        if rng.one_in(2):
            align = number(rng)
        var non_integral = rng.one_in(2)
        layout.append(MemLayout(mem, unit, pointer, order, align, non_integral))
