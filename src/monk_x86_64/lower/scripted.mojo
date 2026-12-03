"""Private external-call symbols in the harness's scripted native build."""

from std.collections import Dict
from std.memory import ArcPointer

from monk_ir.ir.attr import Type
from monk_ir.ir.module import Func, Module
from monk_ir.summary import value_types
from monk_x86_64.abi.abi import hex_symbol


def variadic_prefixes(m: Module) -> Dict[String, Int]:
    """The number of fixed parameters at each variadic declaration."""
    var out = Dict[String, Int]()
    for item in m.items:
        match item:
            case .extern_(e):
                if e.variadic:
                    out[e.name] = len(e.params)
            case _:
                pass
    return out^


struct ScriptedCalls(Copyable, Movable):
    """The declaration and actual SSA types needed to name a native stub."""

    var prefixes: ArcPointer[Dict[String, Int]]
    var types: Dict[String, Type]

    def __init__(out self, f: Func, prefixes: ArcPointer[Dict[String, Int]]):
        self.prefixes = prefixes
        self.types = value_types(f)

    def symbol(self, name: String, operands: List[String]) raises -> String:
        """A variadic stub's suffix identifies the types actually passed."""
        var label = hex_symbol("__monk_world_call_", name)
        var fixed = self.prefixes[].get(name)
        if fixed:
            var extras = List[String]()
            for i in range(fixed.value(), len(operands)):
                extras.append(String(self.types[operands[i]]))
            label += hex_symbol("_v", ",".join(extras))
        return label^
