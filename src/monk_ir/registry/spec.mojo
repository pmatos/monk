"""What a dialect implements: the rules of its ops, its types and its
functions, and what each is asked about (`DialectSignature`, `DialectText`,
`DialectValidation`, `DialectEffects` and `DialectCall` in `lean/Koan`). The
port of funk's `registry/spec.rs`, `item_kind.rs` and `region_kind.rs`.

funk's specs are trait objects. Mojo has none, so each spec here is a struct
of thin function pointers, one per question, each of which gets the spec's
word: an op family's file gives the same functions to each op of the family,
and they read the op's name as funk's family structs read their field. A
question that funk answers by a default method has a default function here
(ADR-2026-11-30-1717).
"""

from monk_ir.effects import Effects
from monk_ir.ir.attr import Attr, Type
from monk_ir.ir.layout import MemLayout, memory
from monk_ir.ir.module import DialectItem, Func, SymbolTable


@fieldwise_init
struct OpTypes(Copyable, Movable):
    """What an op instance is used at: its attributes and the types of its
    operands and results. The parser finds the types where the values are
    defined; the verifier looks them up in the function."""

    var attrs: List[Attr]
    """The op's attributes."""
    var operands: List[Type]
    """The types of the op's operands, in order."""
    var results: List[Type]
    """The types of the op's results, in order."""


struct OpShape(Copyable, Equatable, Movable):
    """What a decoded op instance says about itself: the rest of its
    `DialectSignature` and the symbols it refers to."""

    var terminator: Bool
    """Whether the op ends a block."""
    var successors: Int
    """How many successors the op has. Only terminators have any."""
    var symbols: List[String]
    """Function symbols referenced by the op, in order."""
    var regions: List[String]
    """The kind of each region that the op owns, in order: each a region
    kind of a dialect, never the core's (`regionKinds`)."""

    var callee_refs: List[Int]
    """Indices in `symbols` that may name declarations as well as definitions."""
    var picks_callee: Bool
    """Whether the op selects a callee from its operands when it runs."""

    def __init__(
        out self,
        terminator: Bool,
        successors: Int,
        var symbols: List[String],
        var regions: List[String],
        picks_callee: Bool = False,
    ):
        """An op with statically named references, which picks its callee
        when it runs exactly when `picks_callee` is set."""
        self.terminator = terminator
        self.successors = successors
        self.symbols = symbols^
        self.regions = regions^
        self.callee_refs = List[Int]()
        self.picks_callee = picks_callee

    def __init__(out self):
        """The shape of an op that ends no block and refers to nothing."""
        self = Self(False, 0, [], [])

    def add_callee_ref(mut self, var symbol: String):
        """Refer to a callable symbol, either a definition or a declaration."""
        self.callee_refs.append(len(self.symbols))
        self.symbols.append(symbol^)


@fieldwise_init
struct OpContext(Copyable, Movable):
    """What a dialect's op rule may look at: the module's symbol table and
    the enclosing function (`OpContext` in
    `lean/Koan/Validation/Scope.lean`)."""

    var symbols: SymbolTable
    """The symbols of the module."""
    var func: String
    """The symbol of the enclosing function."""
    var results: List[Type]
    """The result types of the enclosing function."""

    var target: Optional[String]
    """The target declared by the symbol table containing the op."""

    def __init__(
        out self,
        var symbols: SymbolTable,
        var func: String,
        var results: List[Type],
    ):
        self = Self(symbols^, func^, results^, None)


@fieldwise_init
struct FuncContext(Copyable, Movable):
    """What a dialect's function rule may look at beside the function: the
    module's symbol table, with its functions' attributes and its layouts,
    and the entries of the module's data layout (`FuncContext` in
    `lean/Koan/Validation/Scope.lean`)."""

    var symbols: SymbolTable
    """The symbols of the module."""
    var entries: MemEntries
    """Each memory's entry of the module's data layout."""


comptime WidthPairs = List[Tuple[UInt32, UInt32]]
"""Memories, each with a width in bits."""


def no_check(name: String, cx: OpContext, op: OpTypes) raises:
    """An op with no rule beyond its signature: every decoded instance obeys
    it."""
    return


def no_attr_types(name: String, attrs: List[Attr]) -> List[Type]:
    """An op that carries no type in its attributes."""
    return List[Type]()


def no_widths(name: String, op: OpTypes) -> WidthPairs:
    """An op that writes no values into units and turns no pointer into an
    integer."""
    return WidthPairs()


def no_callee(name: String, op: OpTypes) -> Optional[String]:
    """An op that calls no function."""
    return None


struct OpSpec(Copyable, Movable):
    """One op of a dialect: its name and its rules."""

    var name: String
    """The op's name, such as `add` or `toy.br`: a bare word for the core,
    and the dialect's name, a `.` and a word for any other dialect."""
    var decode: def(String, OpTypes) thin raises -> OpShape
    """Decodes the op instance used at `op`: its shape, or raises why no
    instance of this op has these attributes, operand types and result
    types. A text whose op does not decode is a parse error
    (ADR-2026-10-29-2014)."""
    var check: def(String, OpContext, OpTypes) thin raises
    """The dialect's own rule for a decoded op, beyond its signature. A
    broken rule is a validation error."""
    var effects: def(String, OpTypes) thin -> Effects
    """The effects of the op instance used at `op`, which decodes, as
    `Core.Op.effects` gives them (ADR-2026-11-09-1541). An op without
    `control` is not a terminator."""
    var attr_types: def(String, List[Attr]) thin -> List[Type]
    """The types that the op instance carries in its attributes, beyond its
    operand and result types (`DialectValidation.opTypes`)."""
    var unit_widths: def(String, OpTypes) thin -> WidthPairs
    """The memories whose units the op instance writes values of, each with
    the width of those values (`DialectValidation.opUnits`)."""
    var asks_unit_widths: Bool
    """Whether `unit_widths` may give a pair for some instance."""
    var addr_widths: def(String, OpTypes) thin -> WidthPairs
    """The memories whose pointers the op instance turns into integers or
    back, each with the width of the integer (`DialectValidation.opAddrs`)."""
    var asks_addr_widths: Bool
    """Whether `addr_widths` may give a pair for some instance."""
    var callee: def(String, OpTypes) thin -> Optional[String]
    """The symbol of the function that the op instance calls, or `None`
    (`callee?`, `DialectCall`)."""

    def __init__(
        out self,
        var name: String,
        decode: def(String, OpTypes) thin raises -> OpShape,
        effects: def(String, OpTypes) thin -> Effects,
    ):
        """The op `name` with these rules, and the defaults for the rest:
        no rule beyond its signature, no types in its attributes, no widths
        and no callee."""
        self.name = name^
        self.decode = decode
        self.check = no_check
        self.effects = effects
        self.attr_types = no_attr_types
        self.unit_widths = no_widths
        self.asks_unit_widths = False
        self.addr_widths = no_widths
        self.asks_addr_widths = False
        self.callee = no_callee

    def with_check(
        var self, check: def(String, OpContext, OpTypes) thin raises
    ) -> OpSpec:
        """The op with its own rule `check`."""
        self.check = check
        return self^

    def with_attr_types(
        var self, f: def(String, List[Attr]) thin -> List[Type]
    ) -> OpSpec:
        """The op with the types `f` gives from its attributes."""
        self.attr_types = f
        return self^

    def with_unit_widths(
        var self, f: def(String, OpTypes) thin -> WidthPairs
    ) -> OpSpec:
        """The op with the unit widths that `f` gives."""
        self.unit_widths = f
        self.asks_unit_widths = True
        return self^

    def with_addr_widths(
        var self, f: def(String, OpTypes) thin -> WidthPairs
    ) -> OpSpec:
        """The op with the address widths that `f` gives."""
        self.addr_widths = f
        self.asks_addr_widths = True
        return self^

    def with_callee(
        var self, f: def(String, OpTypes) thin -> Optional[String]
    ) -> OpSpec:
        """The op with the callee that `f` gives."""
        self.callee = f
        return self^


__union TypeCheck(Copyable, Equatable, Movable):
    """What a dialect says about a type it decodes."""

    case valid()
    """The type decodes and is valid."""
    case invalid(String)
    """The type decodes, but validation rejects it, as it rejects `i0`."""
    case malformed(String)
    """The type does not decode, as `i16777216` does not: a parse error."""


@fieldwise_init
struct MemEntries(Copyable, Movable):
    """Each memory's entry of a module's data layout, for a dialect's
    `field_shape`."""

    var layout: List[MemLayout]
    """The module's data layout."""

    def entry(self, n: UInt64) -> MemLayout:
        """The entry of the memory `n`, or the default entry when the layout
        declares none."""
        if n <= UInt64(UInt32.max):
            var e = memory(self.layout, UInt32(n))
            if e:
                return e.value().copy()
        return MemLayout.default()


def no_memory(ty: Type) -> Optional[UInt32]:
    """A dialect without pointer types."""
    return None


@fieldwise_init
struct SigPlace(Copyable, Movable):
    """Where the attributes of a signature sit (`SigPlace` in
    `lean/Koan/Validation/Scope.lean`): after a parameter's type, or after
    the type of one of a function's results. Build one with `param` or
    `of_result`."""

    var results: Optional[Int]
    """The number of the function's results, for a result's place; `None`
    for a parameter's."""

    @staticmethod
    def param() -> SigPlace:
        """A parameter's place, `param`."""
        return SigPlace(None)

    @staticmethod
    def of_result(count: Int) -> SigPlace:
        """The place of one of `count` results, `result count`."""
        return SigPlace(count)

    def is_result(self) -> Bool:
        """Whether the place is a result's."""
        return Bool(self.results)


def no_place_effects(ty: Type, attrs: List[Attr]) -> Effects:
    """A type whose places of a signature declare no effects."""
    return Effects.pure()


def no_sig_attrs(
    ty: Type, attrs: List[Attr], place: SigPlace, symbols: SymbolTable
) -> Bool:
    """A type that carries no attributes in a function's signature."""
    return len(attrs) == 0


def no_field_shape(
    ty: Type, entries: MemEntries, n: UInt64
) -> Optional[Tuple[UInt128, UInt128]]:
    """A dialect whose types may not be fields."""
    return None


struct TypeSpec(Copyable, Movable):
    """The types of a dialect. The registry asks it only about types whose
    head word names its dialect, so a spec of `toy` that claims `f32` is
    never asked."""

    var check: def(Type) thin -> Optional[TypeCheck]
    """What the dialect says about a type, or `None` if it is not one of
    its types."""
    var memory: def(Type) thin -> Optional[UInt32]
    """The memory that a pointer type of the dialect points into
    (`DialectValidation.tyMemory`)."""
    var sig_attrs: def(Type, List[Attr], SigPlace, SymbolTable) thin -> Bool
    """Whether a parameter or result of the type may carry the attributes
    after its type, at its place, given the layouts of the function's table
    (`DialectValidation.validSigAttrs`). The Lean rule sees each layout as
    its memory and its fields' counts (`LayoutRef`), so the rule reads only
    those, through `SymbolTable.layout`, and nothing else of the table."""
    var place_effects: def(Type, List[Attr]) thin -> Effects
    """The effects of the hooks of a call at a place of a signature of the
    type, with its attributes, as its callee sees them
    (`DialectEffects.placeEffects`). A call has them beside its callee's
    ops, so a function's summary joins them."""
    var field_shape: def(Type, MemEntries, UInt64) thin -> Optional[
        Tuple[UInt128, UInt128]
    ]
    """The units that a value of the type takes as a field of an aggregate's
    layout in a memory, and its alignment there (`DialectValidation.fieldShape`,
    ADR-2026-11-16-1546)."""

    def __init__(out self, check: def(Type) thin -> Optional[TypeCheck]):
        """Types that `check` decodes, with the defaults for the rest."""
        self.check = check
        self.memory = no_memory
        self.sig_attrs = no_sig_attrs
        self.place_effects = no_place_effects
        self.field_shape = no_field_shape

    def with_memory(
        var self, f: def(Type) thin -> Optional[UInt32]
    ) -> TypeSpec:
        """The types with the memories that `f` gives."""
        self.memory = f
        return self^

    def with_sig_attrs(
        var self, f: def(Type, List[Attr], SigPlace, SymbolTable) thin -> Bool
    ) -> TypeSpec:
        """The types with the signature attributes that `f` allows."""
        self.sig_attrs = f
        return self^

    def with_place_effects(
        var self, f: def(Type, List[Attr]) thin -> Effects
    ) -> TypeSpec:
        """The types with the effects at a signature's places that `f`
        gives."""
        self.place_effects = f
        return self^

    def with_field_shape(
        var self,
        f: def(Type, MemEntries, UInt64) thin -> Optional[
            Tuple[UInt128, UInt128]
        ],
    ) -> TypeSpec:
        """The types with the field shapes that `f` gives."""
        self.field_shape = f
        return self^


@fieldwise_init
struct FuncSpec(Copyable, Movable):
    """A dialect's own rule over a whole function, for what no op can see
    alone. The verifier calls it on every function, also on one that breaks
    other rules, so it must hold no assumption about the function."""

    var check: def(FuncContext, Func) thin raises
    """The rule, or raises why the function breaks it."""


@fieldwise_init
struct RegionKindSpec(Copyable, Movable):
    """A region kind of a dialect, and its rule (ADR-2026-11-10-1941): how
    values are scoped in a region of the kind, which of its ops end its
    blocks, and where its successors go."""

    var name: String
    """The kind's word, such as `toy.graph`."""
    var check: def(String, FuncContext, Func, Int) thin raises
    """The kind's rule for the region at the given index of the function's
    `body.inner`, or raises why the region breaks it."""


@fieldwise_init
struct ItemKindSpec(Copyable, Movable):
    """A kind of item and its rule (ADR-2026-11-09-1543)."""

    var name: String
    """The kind's word, such as `toy.cell`."""
    var check: def(String, FuncContext, DialectItem) thin raises
    """The dialect's rule for an item of this kind, or raises why the item
    breaks it."""
