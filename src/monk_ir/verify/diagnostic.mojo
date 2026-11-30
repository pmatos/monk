"""A problem with a module and where in the module it is: the
`Diagnostic` of funk's `verify/mod.rs`."""

from monk_ir.ir.body import Block
from monk_ir.ir.location import LocRef
from monk_ir.text.chars import print_symbol


@fieldwise_init
struct Diagnostic(Copyable, Equatable, Movable, Writable):
    """A problem with a module, such as a broken rule of validation, and
    where in the module it is. A backend reports the parts it cannot lower
    with it too."""

    var message: String
    """What is wrong."""
    var func: Optional[String]
    """The symbol of the item, when the rule is about one."""
    var block: Optional[String]
    """The label of the block, when the rule is about one."""
    var op: Optional[Int]
    """The index of the op in its block, when the rule is about one."""
    var loc: Optional[LocRef]
    """The IR location: the op's location reference, or for a block the
    reference of its first op."""

    @staticmethod
    def module(var message: String) -> Diagnostic:
        """A diagnostic about the module as a whole."""
        return Diagnostic(message^, None, None, None, None)

    @staticmethod
    def at_func(func: String, var message: String) -> Diagnostic:
        """A diagnostic about the item `func`."""
        return Diagnostic(message^, Optional(func.copy()), None, None, None)

    @staticmethod
    def at_block(func: String, block: Block, var message: String) -> Diagnostic:
        """A diagnostic about the block `block` of the function `func`. A
        block's IR location is that of its first op."""
        var loc: Optional[LocRef] = None
        if len(block.ops) > 0:
            loc = block.ops[0].loc
        return Diagnostic(
            message^,
            Optional(func.copy()),
            Optional(block.label.copy()),
            None,
            loc,
        )

    @staticmethod
    def at_op(
        func: String, block: Block, index: Int, var message: String
    ) -> Diagnostic:
        """A diagnostic about the op at `index` in block `block` of the
        function `func`, at the op's location."""
        var loc: Optional[LocRef] = None
        if index < len(block.ops):
            loc = block.ops[index].loc
        return Diagnostic(
            message^,
            Optional(func.copy()),
            Optional(block.label.copy()),
            Optional(index),
            loc,
        )

    def path(self) -> List[String]:
        """Where the rule broke, as `@f ^block op N`, with the parts that
        apply."""
        var path = List[String]()
        if self.func:
            path.append(print_symbol(self.func.value()))
        if self.block:
            path.append(String("^", self.block.value()))
        if self.op:
            path.append(String("op ", self.op.value()))
        return path^

    def write_to(self, mut writer: Some[Writer]):
        """Writes the path, the IR location and the message, as funk's
        `Display` does."""
        var path = self.path()
        if self.loc:
            path.append(String("at ", self.loc.value()))
        if len(path) == 0:
            writer.write(self.message)
            return
        for i in range(len(path)):
            if i > 0:
                writer.write(" ")
            writer.write(path[i])
        writer.write(": ", self.message)
