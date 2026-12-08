"""The table of op families: which lowering each op has, the
`lowering` of funk's `lower/mod.rs`.

Each op family of the core dialect has a file of its own in `lower/`, and
lowers its ops by name with a `lowering(name) -> Optional[Lower]` of its
own. A later family adds its file, its import here and one line to
`families`, in funk's order.
"""

from monk_x86_64.lower import (
    alloca,
    arith,
    bitcast,
    bitwise,
    call,
    cast,
    compare,
    constant,
    control,
    div,
    farith,
    fcompare,
    field_addr,
    float_convert,
    float_to_int,
    freeze,
    frem,
    globals,
    int_to_float,
    memops,
    memory,
    ptr_int,
    tail_call,
)
from monk_x86_64.lower.cx import Lower

comptime Family = def(String) thin -> Optional[Lower]
"""An op family's table: the lowering of each of its ops, by name."""


def families() -> List[Family]:
    """The op families, in the order in which funk's `lowering` asks
    them."""
    return [
        constant.lowering,
        arith.lowering,
        freeze.lowering,
        bitwise.lowering,
        cast.lowering,
        div.lowering,
        compare.lowering,
        fcompare.lowering,
        farith.lowering,
        frem.lowering,
        control.lowering,
        call.lowering,
        tail_call.lowering,
        bitcast.lowering,
        int_to_float.lowering,
        float_convert.lowering,
        float_to_int.lowering,
        memory.lowering,
        field_addr.lowering,
        ptr_int.lowering,
        memops.lowering,
        alloca.lowering,
        globals.lowering,
    ]


def lowering(name: String) -> Optional[Lower]:
    """The lowering of the op named `name`, if the backend has one."""
    var all = families()
    for i in range(len(all)):
        var family: Family = all[i]
        var l = family(name)
        if l:
            return l
    return None
