"""The fields of a module's aggregates' layouts, placed: `Places` of funk's
`lower/field_addr.rs`, in a file of its own so that the lowering context
holds it without importing the field address's lowering, which imports
the context.
"""

from std.collections import Dict

from monk_ir.dialects.core.dialect import core_registry
from monk_ir.ir.aggregate import Field
from monk_ir.ir.module import Module
from monk_ir.registry.registry import Registry
from monk_ir.registry.spec import MemEntries


struct Places(Copyable, Movable):
    """The fields of each layout of a module's own table, by its symbol:
    each field's offset and stride in bytes, or `None` when its type may
    not be a field, which validation rejects."""

    var fields: Dict[String, List[Optional[Tuple[UInt64, Int32]]]]
    """The offset and the stride of each field of each layout."""

    def __init__(out self):
        """No layouts."""
        self.fields = Dict[String, List[Optional[Tuple[UInt64, Int32]]]]()

    @staticmethod
    def of(m: Module) -> Places:
        """The places of `m`'s layouts, the first with each symbol, as
        `SymbolTable.layout` finds it. A module with no layout builds no
        registry."""
        var places = Places()
        var core: Optional[Registry] = None
        var entries = MemEntries(m.layout.copy())
        for item in m.items:
            match item:
                case .aggregate(a):
                    if a.name in places.fields:
                        continue
                    if not core:
                        core = core_registry()
                    var fields = List[Optional[Tuple[UInt64, Int32]]]()
                    for f in a.fields:
                        var shape = core.value().field_shape(
                            f.ty, entries, a.memory
                        )
                        if not shape:
                            fields.append(None)
                            continue
                        var s = shape.value()
                        var stride = Field.stride(s[0], s[1])
                        # A type of at most `2^24 - 1` bits takes at most
                        # 2^21 bytes, so a stride fits an immediate.
                        fields.append((f.offset, Int32(Int(stride))))
                    places.fields[a.name] = fields^
                case _:
                    pass
        return places^
