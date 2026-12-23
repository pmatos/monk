"""Private external-call symbols in the harness's scripted native build.

A declaration's direct call goes to the observer's stub
`__monk_world_call_<hex name>`, and a variadic declaration's to the stub
for the types that the site passes after the fixed parameters,
`__monk_world_call_<hex name>_v<hex types>`, where an extra operand that
the call marks `byval(i, @L)` reads `ptr byval(@L)`. A declaration's address,
however the module takes it, is its stub's address. A variadic
declaration has one stub per list of extra types, so its address is the
canonical `__monk_world_addr_<hex name>`, which the observer defines as a
trap: a `call_indirect` that the address reaches calls the `_v` stub for
its own types instead (the human's ruling on #178, 2026-12-05).
"""

from std.collections import Dict, Set
from std.memory import ArcPointer

from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import Func, Module
from monk_ir.summary import value_types
from monk_x86_64.abi.abi import hex_symbol
from monk_ir.text.chars import print_symbol
from monk_x86_64.lower.callee import Callee, site_index


struct ScriptedCalls(Copyable, Movable):
    """The actual SSA types needed to name a native stub, and the
    declarations whose address the module takes: the only ones that a
    pointer in a scripted build can reach."""

    var types: Dict[String, Type]
    var taken: Set[String]

    def __init__(out self, f: Func, taken: Set[String]):
        self.types = value_types(f)
        self.taken = taken.copy()

    def symbol(
        self,
        name: String,
        signature: Callee,
        operands: List[String],
        start: Int = 0,
        attrs: List[Attr] = List[Attr](),
    ) raises -> String:
        """The stub that a call of `name` with the arguments `operands`
        from `start` on goes to. A variadic stub's suffix identifies the
        types actually passed after the declaration's fixed parameters,
        each extra operand that the call's `attrs` mark `byval(i, @L)` as
        its type then `byval(@L)`, as `scripts/harness/world_stubs.py`
        names it."""
        var label = hex_symbol("__monk_world_call_", name)
        if signature.variadic:
            var marked = Dict[Int, String]()
            for k in range(1, len(attrs)):
                var i = site_index(attrs[k])
                if i:
                    var at = attrs[k].app_args("byval").value()[1].text()
                    marked[i.value()] = String(" byval(", print_symbol(at), ")")
            var extras = List[String]()
            var first = start + len(signature.signature.params)
            for i in range(first, len(operands)):
                extras.append(
                    String(self.types[operands[i]], marked.get(i - start, ""))
                )
            label += hex_symbol("_v", ",".join(extras))
        return label^


def stub_address(name: String, variadic: Bool) -> String:
    """The symbol whose address a scripted build gives for the declaration
    `name`: its stub, or a variadic declaration's canonical trap."""
    if variadic:
        return hex_symbol("__monk_world_addr_", name)
    return hex_symbol("__monk_world_call_", name)


comptime Items = ArcPointer[Dict[String, Tuple[UInt32, UInt32]]]
"""Each module item's kind (0 function, 1 global, 2 declaration) and its
ordinal among the items of that kind, as the provenance observer names it."""


def provenance_items(m: Module) -> Items:
    var out = Dict[String, Tuple[UInt32, UInt32]]()
    var functions: UInt32 = 0
    var globals: UInt32 = 0
    var declarations: UInt32 = 0
    for item in m.items:
        match item:
            case .func(f):
                out[f.name] = (0, functions)
                functions += 1
            case .global_(g):
                out[g.name] = (1, globals)
                globals += 1
            case .extern_(e):
                out[e.name] = (2, declarations)
                declarations += 1
            case _:
                pass
    return ArcPointer(out^)
