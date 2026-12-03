"""External declarations (`Extern` in `lean/Koan/Syntax/Module.lean`,
ADR-2026-11-09-1547): functions that monk did not compile, which a module
names by a symbol and a signature, with no body. The port of funk's
`ir/extern_decl.rs`.
"""

from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import Def


def attrs_of(lists: List[List[Attr]], i: Int) -> List[Attr]:
    """The attributes of the place at `i`: none past those held."""
    if i < len(lists):
        return lists[i].copy()
    return List[Attr]()


struct Extern(Copyable, Equatable, Movable):
    """An external declaration: an item of the core's kind `extern`, written
    as a function's header with an empty body,
    `extern @printf(%fmt: ptr, ...) -> i32 {` and `}`. Its parameters and
    results carry attributes as a function's do, held the same way, and its
    parameters may end in `...`."""

    var name: String
    """The declaration's symbol, without `@`. Any string."""
    var params: List[Def]
    """The parameters, each named as the text writes it."""
    var results: List[Type]
    """The result types."""
    var param_attrs: List[List[Attr]]
    """The attributes of each parameter, with the empty lists at the end
    left out (`Extern.paramAttrs`)."""
    var result_attrs: List[List[Attr]]
    """The attributes of each result, held as the parameters' are."""
    var variadic: Bool
    """Whether the parameters end in `...`."""

    var nocallback: Bool
    """Whether the declaration promises never to call back into Koan."""

    def __init__(
        out self,
        var name: String,
        var params: List[Def],
        var results: List[Type],
        var param_attrs: List[List[Attr]],
        var result_attrs: List[List[Attr]],
        variadic: Bool,
        nocallback: Bool = False,
    ):
        self.name = name^
        self.params = params^
        self.results = results^
        self.param_attrs = param_attrs^
        self.result_attrs = result_attrs^
        self.variadic = variadic
        self.nocallback = nocallback

    def __init__(out self, var name: String):
        """The declaration `@name` with no parameters or results."""
        self.name = name^
        self.params = List[Def]()
        self.results = List[Type]()
        self.param_attrs = List[List[Attr]]()
        self.result_attrs = List[List[Attr]]()
        self.variadic = False
        self.nocallback = False

    def param_attrs_of(self, i: Int) -> List[Attr]:
        """The attributes of the parameter at `i`: none past those held."""
        return attrs_of(self.param_attrs, i)

    def result_attrs_of(self, i: Int) -> List[Attr]:
        """The attributes of the result at `i`: none past those held."""
        return attrs_of(self.result_attrs, i)

    def types(self) -> List[Type]:
        """Every type that the declaration states: its parameters' types,
        then its results (`Extern.types`)."""
        var out = List[Type]()
        for p in self.params:
            out.append(p.ty.copy())
        for t in self.results:
            out.append(t.copy())
        return out^
