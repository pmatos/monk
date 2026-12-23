"""The registered dialects (G0, ADR-2026-10-29-2016; ADR-2026-10-30-1146): the
port of funk's `registry.rs`.

An op is data: a name, attributes, operands, successors, regions and a
location. Each dialect registers its ops and its types here, and the parser
and the verifier ask the registry what each op and type means.

A word belongs to the dialect named before its first `.`, and a bare word to
the core (ADR-2026-11-09-1543). Registration checks that each op of a
dialect is written under the dialect's name, so the map of op names routes
each op to its dialect. A type goes to the dialect that its head word names,
and only that dialect's type specs are asked about it. A region kind and a
kind of item are registered under their dialect's name as an op is.
"""

from monk_ir.effects import Effects
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.module import SymbolTable
from monk_ir.ir.names import is_word, word_dialect
from monk_ir.registry.errors import RegistryError
from monk_ir.registry.spec import (
    FuncSpec,
    ItemKindSpec,
    MemEntries,
    OpSpec,
    OpTypes,
    RegionKindSpec,
    SigPlace,
    TypeCheck,
    TypeSpec,
)

comptime CORE = "core"
"""The core dialect's name."""


struct Dialect(Copyable, Movable):
    """A dialect: a name, the dialects it depends on, its ops, its types,
    its function rules, its region kinds and its kinds of item."""

    var name: String
    """The dialect's name: a word with no `.`."""
    var deps: List[String]
    """The names of the dialects it depends on, whose types its ops may
    take. Each must be registered before it."""
    var ops: List[OpSpec]
    var types: List[TypeSpec]
    var func_rules: List[FuncSpec]
    var region_kinds: List[RegionKindSpec]
    var item_kinds: List[ItemKindSpec]

    def __init__(out self, var name: String):
        """A dialect with no dependencies, ops, types or rules yet."""
        self.name = name^
        self.deps = List[String]()
        self.ops = List[OpSpec]()
        self.types = List[TypeSpec]()
        self.func_rules = List[FuncSpec]()
        self.region_kinds = List[RegionKindSpec]()
        self.item_kinds = List[ItemKindSpec]()

    def depends_on(var self, var dialect: String) -> Dialect:
        """Adds a dialect that this one depends on, unless it is already
        there."""
        if dialect not in self.deps:
            self.deps.append(dialect^)
        return self^

    def op(var self, var op: OpSpec) -> Dialect:
        """Adds an op."""
        self.ops.append(op^)
        return self^

    def with_types(var self, var types: TypeSpec) -> Dialect:
        """Adds a family of types."""
        self.types.append(types^)
        return self^

    def func_rule(var self, var rule: FuncSpec) -> Dialect:
        """Adds a rule over whole functions."""
        self.func_rules.append(rule^)
        return self^

    def region_kind(var self, var kind: RegionKindSpec) -> Dialect:
        """Adds a region kind and its rule."""
        self.region_kinds.append(kind^)
        return self^

    def item_kind(var self, var kind: ItemKindSpec) -> Dialect:
        """Adds a kind of item and its rule."""
        self.item_kinds.append(kind^)
        return self^


def written_under(op: StringSpan, prefix: Optional[String]) -> Bool:
    """Whether `op` is written under `prefix`: a bare word for the core,
    whose prefix is `None`, and the prefix, a `.` and a word for any other
    dialect."""
    if not prefix:
        return not word_dialect(op)
    var p = prefix.value()
    if not op.startswith(p):
        return False
    var rest = op[byte = p.byte_length() :]
    return rest.startswith(".") and is_word(rest[byte=1:])


@fieldwise_init
struct Registered(Copyable, Movable):
    """A registered dialect: its name, its dependencies and its types."""

    var name: String
    var deps: List[String]
    var types: List[TypeSpec]


struct Registry(Copyable, Movable):
    """The registered dialects, their ops by name, their types, their
    function rules, their region kinds by name and their kinds of item by
    name."""

    var dialects: List[Registered]
    var op_specs: List[OpSpec]
    """Every registered op, in the order registered."""
    var op_dialects: List[Int]
    """The index in `dialects` of each op's dialect."""
    var op_index: Dict[String, Int]
    """Each op's index in `op_specs`, by name."""
    var func_rules: List[FuncSpec]
    var kinds: Dict[String, RegionKindSpec]
    var item_kinds: Dict[String, ItemKindSpec]

    def __init__(out self):
        """A registry with no dialects."""
        self.dialects = List[Registered]()
        self.op_specs = List[OpSpec]()
        self.op_dialects = List[Int]()
        self.op_index = Dict[String, Int]()
        self.func_rules = List[FuncSpec]()
        self.kinds = Dict[String, RegionKindSpec]()
        self.item_kinds = Dict[String, ItemKindSpec]()

    def dialect_index(self, name: StringSpan) -> Optional[Int]:
        """The index of the registered dialect named `name`."""
        for i in range(len(self.dialects)):
            if self.dialects[i].name == name:
                return i
        return None

    def register(mut self, var dialect: Dialect) raises RegistryError:
        """Registers a dialect, or fails without changing the registry. Its
        name must be new and a word with no `.`, each dialect it depends on
        must be registered, each op must be a new word that names it, and
        each region kind and each kind of item a new word `name.word` of a
        dialect other than the core, which registers neither."""
        var name = dialect.name
        if not is_word(name) or "." in name:
            raise RegistryError(
                RegistryError.DIALECT_NAME_NOT_A_PREFIX, name, ""
            )
        if self.dialect_index(name):
            raise RegistryError(RegistryError.DUPLICATE_DIALECT, name, "")
        for dep in dialect.deps:
            if not self.dialect_index(dep):
                raise RegistryError(RegistryError.MISSING_DEPENDENCY, name, dep)
        var prefix: Optional[String] = None
        if name != CORE:
            prefix = name
        var names = List[String]()
        for op in dialect.ops:
            if not is_word(op.name):
                raise RegistryError(
                    RegistryError.OP_NAME_NOT_A_WORD, name, op.name
                )
            if not written_under(op.name, prefix):
                raise RegistryError(
                    RegistryError.OP_OUTSIDE_DIALECT, name, op.name
                )
            if op.name in self.op_index or op.name in names:
                raise RegistryError(RegistryError.DUPLICATE_OP, name, op.name)
            names.append(op.name)
        var kinds = List[String]()
        for k in dialect.region_kinds:
            if not is_word(k.name):
                raise RegistryError(RegistryError.KIND_NOT_A_WORD, name, k.name)
            if not prefix or not written_under(k.name, prefix):
                raise RegistryError(
                    RegistryError.KIND_OUTSIDE_DIALECT, name, k.name
                )
            if k.name in self.kinds or k.name in kinds:
                raise RegistryError(RegistryError.DUPLICATE_KIND, name, k.name)
            kinds.append(k.name)
        var item_kinds = List[String]()
        for k in dialect.item_kinds:
            if not is_word(k.name):
                raise RegistryError(
                    RegistryError.ITEM_KIND_NOT_A_WORD, name, k.name
                )
            if not prefix or not written_under(k.name, prefix):
                raise RegistryError(
                    RegistryError.ITEM_KIND_OUTSIDE_DIALECT, name, k.name
                )
            if k.name in self.item_kinds or k.name in item_kinds:
                raise RegistryError(
                    RegistryError.DUPLICATE_ITEM_KIND, name, k.name
                )
            item_kinds.append(k.name)
        var index = len(self.dialects)
        for op in dialect.ops:
            self.op_index[op.name] = len(self.op_specs)
            self.op_specs.append(op.copy())
            self.op_dialects.append(index)
        for r in dialect.func_rules:
            self.func_rules.append(r.copy())
        for k in dialect.region_kinds:
            self.kinds[k.name] = k.copy()
        for k in dialect.item_kinds:
            self.item_kinds[k.name] = k.copy()
        self.dialects.append(
            Registered(name^, dialect.deps.copy(), dialect.types.copy())
        )

    def op(self, name: String) -> Optional[OpSpec]:
        """The registered op named `name`."""
        var i = self.op_index.get(name)
        if not i:
            return None
        return self.op_specs[i.value()].copy()

    def effects(self, name: String, op: OpTypes) -> Optional[Effects]:
        """The effects of the op named `name` at `op`, as the dialect that
        its word names declares them, or `None` if no dialect registered
        it."""
        var i = self.op_index.get(name)
        if not i:
            return None
        ref spec = self.op_specs[i.value()]
        return spec.effects(spec.name, op)

    def dialect_of(self, name: String) -> Optional[String]:
        """The dialect that registered the op named `name`."""
        var i = self.op_index.get(name)
        if not i:
            return None
        return self.dialects[self.op_dialects[i.value()]].name

    def is_extension(self, name: StringSpan) -> Bool:
        """Whether a module's dialect set may name `name`: a registered
        dialect other than the core, which every module holds and none
        names."""
        return name != CORE and Bool(self.dialect_index(name))

    def dependencies(self, name: StringSpan) -> Optional[List[String]]:
        """The dialects that the registered dialect `name` depends on."""
        var i = self.dialect_index(name)
        if not i:
            return None
        return self.dialects[i.value()].deps.copy()

    def region_kind(self, name: String) -> Optional[RegionKindSpec]:
        """The registered region kind named `name`, with its rule."""
        return self.kinds.get(name)

    def item_kind(self, name: String) -> Optional[ItemKindSpec]:
        """The registered kind of item named `name`, with its rule."""
        return self.item_kinds.get(name)

    def head_dialect(self, ty: Type) -> String:
        """The dialect that the head word of `ty` names."""
        var d = word_dialect(ty.name)
        return d.value() if d else String(CORE)

    def check_type(self, ty: Type) -> TypeCheck:
        """What the dialect that `ty`'s head word names says about `ty`. A
        type that its dialect does not claim, or whose dialect is not
        registered, does not decode."""
        var name = self.head_dialect(ty)
        var i = self.dialect_index(name)
        if not i:
            return TypeCheck.malformed(
                String(
                    ty,
                    " is not a type: no dialect named ",
                    name,
                    " is registered",
                )
            )
        for t in self.dialects[i.value()].types:
            var c = t.check(ty)
            if c:
                return c.value().copy()
        return TypeCheck.malformed(String(ty, " is not a type of ", name))

    def type_memory(self, ty: Type) -> Optional[UInt32]:
        """The memory that `ty` points into, as the dialect that its head
        word names says, if it names one."""
        var i = self.dialect_index(self.head_dialect(ty))
        if not i:
            return None
        for t in self.dialects[i.value()].types:
            var m = t.memory(ty)
            if m:
                return m
        return None

    def sig_attrs(
        self,
        ty: Type,
        attrs: List[Attr],
        place: SigPlace,
        symbols: SymbolTable,
    ) -> Bool:
        """Whether a parameter or result of type `ty` at `place` may carry
        the attributes `attrs` in a function's signature, given the layouts
        of the function's table `symbols`, as the dialect that its head word
        names says (`validSigAttrs`). A type that no registered dialect
        claims carries none."""
        var i = self.dialect_index(self.head_dialect(ty))
        if i:
            for t in self.dialects[i.value()].types:
                if t.check(ty):
                    return t.sig_attrs(ty, attrs, place, symbols)
        return len(attrs) == 0

    def place_effects(self, ty: Type, attrs: List[Attr]) -> Effects:
        """The effects of a call at a place of a signature of type `ty`
        with the attributes `attrs`, as the dialect that its head word
        names says (`placeEffects`). A type that no registered dialect
        claims declares none."""
        var i = self.dialect_index(self.head_dialect(ty))
        if i:
            for t in self.dialects[i.value()].types:
                if t.check(ty):
                    return t.place_effects(ty, attrs)
        return Effects.pure()

    def field_shape(
        self, ty: Type, entries: MemEntries, n: UInt64
    ) -> Optional[Tuple[UInt128, UInt128]]:
        """The units and the alignment of a field of type `ty` in the memory
        `n`, as the dialect that its head word names says, if it may be a
        field."""
        var i = self.dialect_index(self.head_dialect(ty))
        if not i:
            return None
        for t in self.dialects[i.value()].types:
            var s = t.field_shape(ty, entries, n)
            if s:
                return s
        return None
