"""Modules, items and functions (`lean/Koan/Syntax/Module.lean`): the port of
the items of funk's `ir/module.rs`, of `ir/nested.rs` and of the builder in
`ir/build.rs`.

Modules nest to any depth (ADR-2026-11-10-1510): a nested module holds
items, which may be modules in turn. A Mojo type cannot hold itself, so a
`Module` keeps every module nested in it, at any depth, in one list,
`nested`, and an item that is a nested module holds its index there.
"""

from std.collections import Dict
from std.hash import Hasher

from monk_ir.ir.aggregate import Aggregate
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.body import BLOCK, OP, Block, Body, Def
from monk_ir.ir.extern_decl import Extern, attrs_of
from monk_ir.ir.globals import INTERNAL, Global
from monk_ir.ir.layout import MemLayout
from monk_ir.ir.location import LocTable

comptime OWN = -1
"""The symbol table of a module's own items, among its tables."""


@fieldwise_init
struct FuncType(Copyable, Equatable, Movable):
    """The type of a function: what it takes and what it returns."""

    var params: List[Type]
    """The parameter types."""
    var results: List[Type]
    """The result types."""


def trim_attrs(var attrs: List[List[Attr]]) -> List[List[Attr]]:
    """The lists of attributes `attrs`, with the empty lists at the end left
    out: the form a `Func` holds them in (`trimAttrs`)."""
    while len(attrs) > 0 and len(attrs[len(attrs) - 1]) == 0:
        _ = attrs.pop()
    return attrs^


def attrs_trimmed(attrs: List[List[Attr]], n: Int) -> Bool:
    """Whether the lists of attributes `attrs` of `n` places are in the form
    a `Func` holds them in (`AttrsTrimmed`): at most one list per place, and
    no empty list at the end."""
    return len(attrs) <= n and (
        len(attrs) == 0 or len(attrs[len(attrs) - 1]) > 0
    )


def push_attrs(mut lists: List[List[Attr]], index: Int, var attrs: List[Attr]):
    """Sets `attrs` as the attributes of the place at `index`, the one after
    the last place so far, keeping the list in its short form."""
    while len(lists) < index:
        lists.append(List[Attr]())
    lists.append(attrs^)
    lists = trim_attrs(lists^)


struct Func(Copyable, Equatable, Movable):
    """A function: a region isolated from above (H2, ADR-2026-10-29-2011). A
    function owns its body and holds no reference to its module or to other
    functions, which it names only by symbol."""

    var name: String
    """The function's symbol, without `@`. Any string."""
    var params: List[Def]
    """The parameters: the arguments of the entry block."""
    var results: List[Type]
    """The types the function returns: any number, none included."""
    var body: Body
    """The function's blocks, and the regions nested in them."""
    var param_attrs: List[List[Attr]]
    """The attributes that each parameter carries after its type, such as
    the core's extension markers `sext` and `zext` (`Func.paramAttrs`).
    One list per parameter, with the empty lists at the end left out: read
    them with `param_attrs_of`."""
    var result_attrs: List[List[Attr]]
    """The attributes that each result carries after its type, held as the
    parameters' are (`Func.resultAttrs`)."""
    var variadic: Bool
    """Whether the parameters end in `...`. Only an external declaration may
    be variadic: the verifier rejects a function that is."""

    var linkage: Int
    """Module-local by default, or EXPORTED for an externally visible symbol."""

    def __init__(
        out self,
        var name: String,
        var params: List[Def],
        var results: List[Type],
        var body: Body,
        var param_attrs: List[List[Attr]],
        var result_attrs: List[List[Attr]],
        variadic: Bool,
        linkage: Int = INTERNAL,
    ):
        """Build a function from its fields. Omitting linkage makes it internal.
        """
        self.name = name^
        self.params = params^
        self.results = results^
        self.body = body^
        self.param_attrs = param_attrs^
        self.result_attrs = result_attrs^
        self.variadic = variadic
        self.linkage = linkage

    def __init__(out self, var name: String):
        """An empty, internal function named `name`."""
        self = Self(name^, [], [], Body(), [], [], False)

    def param(var self, var name: String, var ty: Type) -> Func:
        """Adds the parameter `%name: ty`."""
        self.params.append(Def(name^, ty^))
        return self^

    def result(var self, var ty: Type) -> Func:
        """Adds a result type."""
        self.results.append(ty^)
        return self^

    def marked_param(
        var self, var name: String, var ty: Type, var attrs: List[Attr]
    ) -> Func:
        """Adds the parameter `%name: ty` with the attributes `attrs` after
        its type."""
        push_attrs(self.param_attrs, len(self.params), attrs^)
        return self^.param(name^, ty^)

    def marked_result(var self, var ty: Type, var attrs: List[Attr]) -> Func:
        """Adds a result type with the attributes `attrs` after it."""
        push_attrs(self.result_attrs, len(self.results), attrs^)
        return self^.result(ty^)

    def with_variadic(var self) -> Func:
        """Ends the parameters in `...`."""
        self.variadic = True
        return self^

    def block(var self, var b: Block) -> Func:
        """Adds a block at the end of the body."""
        self.body.blocks.append(b^)
        return self^

    def param_attrs_of(self, i: Int) -> List[Attr]:
        """The attributes of the parameter at `i`: none past those held."""
        return attrs_of(self.param_attrs, i)

    def result_attrs_of(self, i: Int) -> List[Attr]:
        """The attributes of the result at `i`: none past those held."""
        return attrs_of(self.result_attrs, i)

    def func_type(self) -> FuncType:
        """The function's type."""
        var params = List[Type]()
        for p in self.params:
            params.append(p.ty.copy())
        return FuncType(params^, self.results.copy())

    def types(self) -> List[Type]:
        """Every type that the function states (`Func.types`): its results,
        its parameters, then the arguments and op results of each block, at
        any depth, each block's before those of the blocks nested in its ops."""
        var out = self.results.copy()
        for p in self.params:
            out.append(p.ty.copy())
        for part in self.body.parts():
            if part.kind != BLOCK:
                continue
            var b = self.body.block_at(part.region, part.block)
            for d in b.params:
                out.append(d.ty.copy())
            for o in b.ops:
                for d in o.results:
                    out.append(d.ty.copy())
        return out^


@fieldwise_init
struct DialectItem(Copyable, Equatable, Movable):
    """An item of a kind that a dialect registers (`DialectItem`,
    ADR-2026-11-09-1543): what the one production of an item writes,
    `kind @sym(params) -> results attrs { }`, with an empty body."""

    var kind: String
    """The item's kind: a word of a dialect, `name.word`."""
    var name: String
    """The item's symbol, without `@`. Any string."""
    var params: List[Def]
    """The item's parameters."""
    var results: List[Type]
    """The item's result types."""
    var attrs: List[Attr]
    """The item's attributes, as the text writes them."""

    def __init__(out self, var kind: String, var name: String):
        """The item of kind `kind` with symbol `name`, and no parameters,
        results or attributes."""
        self.kind = kind^
        self.name = name^
        self.params = List[Def]()
        self.results = List[Type]()
        self.attrs = List[Attr]()

    def types(self) -> List[Type]:
        """Every type that the item states: its parameters' types, then its
        results (`DialectItem.types`)."""
        var out = List[Type]()
        for p in self.params:
            out.append(p.ty.copy())
        for t in self.results:
            out.append(t.copy())
        return out^


__union Item(Copyable, Equatable, Movable):
    """An item of a module. Every item is written
    `kind @sym(params) -> results attrs { body }` (N2). The core's kinds are
    `func`, `module` (ADR-2026-11-10-1510), `aggregate`
    (ADR-2026-11-16-1546), `global` (ADR-2026-11-19-0124) and `extern`
    (ADR-2026-11-09-1547), and a dialect registers kinds of its own
    (ADR-2026-11-09-1543)."""

    case func(Func)
    """A function."""
    case module(Int)
    """A nested module, by its index in the module's `nested`."""
    case dialect(DialectItem)
    """An item of a kind that a dialect registers."""
    case aggregate(Aggregate)
    """The layout of an aggregate."""
    case global_(Global)
    """A global."""
    case extern_(Extern)
    """An external declaration."""


def item_name(item: Item, nested: List[NestedModule]) -> String:
    """The item's symbol. A nested module's is in `nested`."""
    match item:
        case .func(f):
            return f.name
        case .module(i):
            return nested[i].name
        case .dialect(d):
            return d.name
        case .aggregate(a):
            return a.name
        case .global_(g):
            return g.name
        case .extern_(e):
            return e.name


def nested_index(item: Item) -> Optional[Int]:
    """The index of the nested module that `item` is, if it is one."""
    match item:
        case .module(i):
            return i
        case _:
            return None


def is_func(item: Item) -> Bool:
    """Whether `item` is a function."""
    match item:
        case .func(_):
            return True
        case _:
            return False


def is_aggregate(item: Item) -> Bool:
    """Whether `item` is an aggregate's layout."""
    match item:
        case .aggregate(_):
            return True
        case _:
            return False


def is_global(item: Item) -> Bool:
    """Whether `item` is a global."""
    match item:
        case .global_(_):
            return True
        case _:
            return False


@fieldwise_init
struct NestedModule(Copyable, Equatable, Movable):
    """A module nested in another, as an item of kind `module`
    (ADR-2026-11-10-1510). Its symbols and its dialect set are its own, not
    its parent's, and the module's one location table serves its ops too."""

    var name: String
    """The module's symbol, without `@`. Any string."""
    var dialects: List[String]
    """The module's own dialect set, in the order the text writes it."""
    var items: List[Item]
    """The module's items, in order."""

    var target: Optional[String]
    """The target declared by this module."""

    def __init__(
        out self,
        var name: String,
        var dialects: List[String],
        var items: List[Item],
    ):
        self.name = name^
        self.dialects = dialects^
        self.items = items^
        self.target = None

    def __init__(out self, var name: String):
        """A nested module with no dialect set and no items."""
        self.name = name^
        self.target = None
        self.dialects = List[String]()
        self.items = List[Item]()


struct Module(Copyable, Equatable, Hashable, Movable):
    """A module: its dialect set, its data layout, its items, then its
    location table. A module is a symbol table over its own items; a nested
    module has a symbol table of its own."""

    var target: Optional[String]
    """The target declared by the root module."""
    var dialects: List[String]
    """The dialect set: the names of the dialects other than the core whose
    words the module writes, in the order the text writes them. Empty for a
    module of the core alone (ADR-2026-11-10-1306)."""
    var layout: List[MemLayout]
    """The data layout: an entry for each memory it declares, in the order
    the text writes them (ADR-2026-11-12-1821). Empty for a module with the
    default memory alone. A nested module has none of its own."""
    var items: List[Item]
    """The module's own items, in order."""
    var nested: List[NestedModule]
    """Every module nested in this one, at any depth, by the index that
    its `Item.module` holds."""
    var locs: LocTable
    """The location table."""

    def __init__(out self):
        """An empty module with an empty location table."""
        self.target = None
        self.dialects = List[String]()
        self.layout = List[MemLayout]()
        self.items = List[Item]()
        self.nested = List[NestedModule]()
        self.locs = LocTable()

    def dialect(var self, var name: String) -> Module:
        """Names the dialect `name` at the end of the dialect set."""
        self.dialects.append(name^)
        return self^

    def memory(var self, var entry: MemLayout) -> Module:
        """Declares a memory at the end of the data layout."""
        self.layout.append(entry^)
        return self^

    def func(var self, var f: Func) -> Module:
        """Adds a function at the end."""
        self.items.append(Item.func(f^))
        return self^

    def add_nested(mut self, var n: NestedModule) -> Int:
        """Keeps `n` among the nested modules and returns its index, for an
        `Item.module`."""
        self.nested.append(n^)
        return len(self.nested) - 1

    def items_of(
        ref self, table: Int
    ) -> ref[self.items, self.nested[0].items] List[Item]:
        """The items of the symbol table `table`: OWN, or a nested
        module's index."""
        if table == OWN:
            return self.items
        return self.nested[table].items

    def dialects_of(
        ref self, table: Int
    ) -> ref[self.dialects, self.nested[0].dialects] List[String]:
        """The dialect set of the symbol table `table`."""
        if table == OWN:
            return self.dialects
        return self.nested[table].dialects

    def tables(self) -> List[Int]:
        """Every symbol table of the module, in the order of
        `Module.tables`: its own, OWN, then that of each nested module, at
        any depth, each before the tables nested in it. The path is kept on
        the heap."""
        var out: List[Int] = [OWN]
        var todo = List[Int]()
        for i in range(len(self.items) - 1, -1, -1):
            var n = nested_index(self.items[i])
            if n:
                todo.append(n.value())
        while len(todo) > 0:
            var t = todo.pop()
            out.append(t)
            ref items = self.nested[t].items
            for i in range(len(items) - 1, -1, -1):
                var n = nested_index(items[i])
                if n:
                    todo.append(n.value())
        return out^

    def symbols(self) -> SymbolTable:
        """The symbol table of this module's own items."""
        return SymbolTable(self.items, self.nested)

    def __hash__[H: Hasher](self, mut hasher: H):
        """Hashes what equal modules share, as funk's derived `Hash` hashes
        equal modules alike: each table's dialect set and the symbols of its
        items, and the labels and op names of each function's body, at any
        depth. The walk keeps its path on the heap and the key grows with
        the module, so a deep module hashes without recursing."""
        var key = String()
        for t in self.tables():
            for d in self.dialects_of(t):
                key += d
                key += "\n"
            for item in self.items_of(t):
                key += item_name(item, self.nested)
                key += "\n"
                match item:
                    case .func(f):
                        for p in f.body.parts():
                            if p.kind == BLOCK:
                                key += f.body.block_at(p.region, p.block).label
                                key += "\n"
                            elif p.kind == OP:
                                key += f.body.op_at(p).name
                                key += "\n"
                    case _:
                        pass
        hasher.update(key.as_bytes())

    def __eq__(self, other: Module) -> Bool:
        """Whether the two modules are the same, wherever their nested
        modules are kept in `nested`."""
        if (
            self.target != other.target
            or self.dialects != other.dialects
            or self.layout != other.layout
            or self.locs != other.locs
        ):
            return False
        # Pairs of tables to compare, one of each module.
        var todo: List[Tuple[Int, Int]] = [(OWN, OWN)]
        while len(todo) > 0:
            var pair = todo.pop()
            ref a = self.items_of(pair[0])
            ref b = other.items_of(pair[1])
            if len(a) != len(b):
                return False
            for i in range(len(a)):
                var am = nested_index(a[i])
                var bm = nested_index(b[i])
                if Bool(am) != Bool(bm):
                    return False
                if not am:
                    if a[i] != b[i]:
                        return False
                    continue
                ref x = self.nested[am.value()]
                ref y = other.nested[bm.value()]
                if (
                    x.name != y.name
                    or x.target != y.target
                    or x.dialects != y.dialects
                ):
                    return False
                todo.append((am.value(), bm.value()))
        return True


struct SymbolTable(Copyable, Movable):
    """The items of one symbol table, by symbol. When two items share a
    symbol, which validation rejects, the first function wins, or else the
    first item; the first aggregate's layout is the symbol's layout, and the
    first global the symbol's global. The table keeps its own copies of the
    function types, layouts and globals that dialects' rules read, so a rule
    needs no reference into the module."""

    var map: Dict[String, Int]
    """The index of the item that each symbol names."""
    var funcs: Dict[String, FuncType]
    """The type of the function that each symbol names."""
    var layouts: Dict[String, Aggregate]
    """The aggregate's layout that each symbol names."""
    var globals: Dict[String, Global]
    """The global that each symbol names."""

    def __init__(out self, items: List[Item], nested: List[NestedModule]):
        """The symbol table of `items`: those of a module, or of a module
        nested in one, whose nested modules are in `nested`. A symbol names
        its first function, as `SymbolTable.symbols` in
        `lean/Koan/Validation/Scope.lean` does, and otherwise its first item;
        its layout is its first aggregate's and its global its first
        global."""
        self.map = Dict[String, Int]()
        self.funcs = Dict[String, FuncType]()
        self.layouts = Dict[String, Aggregate]()
        self.globals = Dict[String, Global]()
        for i in range(len(items)):
            var name = item_name(items[i], nested)
            var first = self.map.get(name)
            if not first:
                self.map[name] = i
            elif not is_func(items[first.value()]) and is_func(items[i]):
                self.map[name] = i
            match items[i]:
                case .func(f):
                    if name not in self.funcs:
                        self.funcs[name] = f.func_type()
                case .aggregate(a):
                    if name not in self.layouts:
                        self.layouts[name] = a.copy()
                case .global_(g):
                    if name not in self.globals:
                        self.globals[name] = g.copy()
                case _:
                    pass

    def get(self, name: String) -> Optional[Int]:
        """The index of the item that `name` names."""
        return self.map.get(name)

    def layout(self, name: String) -> Optional[Aggregate]:
        """The aggregate's layout that `name` names: the first with that
        symbol, whatever other item shares it."""
        return self.layouts.get(name)

    def global_(self, name: String) -> Optional[Global]:
        """The global that `name` names: the first with that symbol,
        whatever other item shares it."""
        return self.globals.get(name)

    def func_type(self, name: String) -> Optional[FuncType]:
        """The type of the function that `name` names."""
        return self.funcs.get(name)
