"""Private external-call symbols in the harness's scripted native build."""

from std.collections import Dict

from monk_ir.ir.attr import Type
from monk_ir.ir.module import Func
from monk_ir.summary import value_types
from monk_x86_64.abi.abi import hex_symbol
from monk_x86_64.lower.callee import Callee


struct ScriptedCalls(Copyable, Movable):
    """The actual SSA types needed to name a native stub."""

    var types: Dict[String, Type]

    def __init__(out self, f: Func):
        self.types = value_types(f)

    def symbol(
        self, name: String, signature: Callee, operands: List[String]
    ) raises -> String:
        """A variadic stub's suffix identifies the types actually passed
        after the declaration's fixed parameters."""
        var label = hex_symbol("__monk_world_call_", name)
        if signature.variadic:
            var extras = List[String]()
            for i in range(len(signature.signature.params), len(operands)):
                extras.append(String(self.types[operands[i]]))
            label += hex_symbol("_v", ",".join(extras))
        return label^
