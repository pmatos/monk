"""What the generator of well-formed modules adds to a valid function:
regions, blocks that no branch reaches, successors that are not defined,
calls of symbols that are not, and toy ops with string and applied
attributes. funk's `Shaper::reshape` and `Shaper::undefined_successor`, of
`generate/wellformed.rs`.
"""

from monk_ir.generate.draw import pick
from monk_ir.generate.rng import Rng
from monk_ir.generate.wellformed.shaper import Shaper, insert
from monk_ir.ir.body import Op, Succ
from monk_ir.ir.module import Func


def reshape(mut s: Shaper, mut rng: Rng, mut f: Func):
    """Adds to `f`, each one often: regions, blocks that no branch reaches,
    successors that are not defined, calls of symbols that are not, and toy
    ops with string and applied attributes."""
    if len(f.body.blocks) == 0:
        return
    if rng.one_in(2):
        for _ in range(Int(1 + rng.below(3))):
            var b = pick(rng, len(f.body.blocks))
            if len(f.body.blocks[b].ops) == 0 or (s.toy and rng.one_in(2)):
                var op = s.toy_op(rng)
                op.regions.extend(s.add_regions(rng, 1, f.body))
                insert(rng, f.body.blocks[b].ops, op^)
            else:
                var k = pick(rng, len(f.body.blocks[b].ops))
                var regions = s.add_regions(rng, 1, f.body)
                f.body.blocks[b].ops[k].regions.extend(regions^)
    if rng.one_in(2):
        for _ in range(Int(1 + rng.below(2))):
            var block = s.block(rng, 1, f.body)
            f.body.blocks.append(block^)
    if rng.one_in(2):
        undefined_successor(s, rng, f)
    if rng.one_in(2):
        var op = s.call(rng, True)
        var b = pick(rng, len(f.body.blocks))
        insert(rng, f.body.blocks[b].ops, op^)
    if s.toy and rng.one_in(2):
        for _ in range(Int(1 + rng.below(3))):
            var op = s.toy_op(rng)
            var b = pick(rng, len(f.body.blocks))
            insert(rng, f.body.blocks[b].ops, op^)


def undefined_successor(mut s: Shaper, mut rng: Rng, mut f: Func):
    """Makes a successor of a terminator of `f` name a block or a value
    that `f` does not define, or adds a `br` to a block it does not."""
    var label = s.undefined_label(rng)
    var arg = s.undefined_value(rng)
    var b = pick(rng, len(f.body.blocks))
    ref ops = f.body.blocks[b].ops
    var found = -1
    for i in range(len(ops) - 1, -1, -1):
        if len(ops[i].succs) > 0:
            found = i
            break
    if found < 0:
        var br = Op("br", s.loc(rng))
        br.succs.append(Succ(label^, [arg^]))
        ops.append(br^)
        return
    ref op = ops[found]
    var k = pick(rng, len(op.succs))
    if rng.one_in(2):
        op.succs[k].label = label^
    else:
        var at = Int(rng.below(UInt64(len(op.succs[k].args) + 1)))
        op.succs[k].args.insert(at, arg^)
