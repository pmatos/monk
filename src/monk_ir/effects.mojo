"""The effects of an op: what it may do beyond computing its results from its
operands (`Effects` in `lean/Koan/Execution/OpEffects.lean`,
ADR-2026-11-09-1541). The port of funk's `effects.rs`.

Each op declares its set through its `OpSpec.effects`, as each op of a Lean
dialect does through `DialectEffects`. The memory-named effects name the
dialect's own memories, or every memory. The core dialect names each memory
of a module by its number (ADR-2026-11-09-1542).

The spec proves each Lean declaration sound: an effect that an op leaves
out, it does not have. A pass may rely on a set here because it equals the
proved one.
"""


@fieldwise_init
struct MemSet(Copyable, Equatable, Movable, Writable):
    """The memories an effect touches: the listed ones, or every memory."""

    var every: Bool
    """Whether the set is every memory, as an external call may touch."""
    var memories: List[String]
    """The memories, when the set is not every memory. The empty list
    touches no memory."""

    @staticmethod
    def none() -> MemSet:
        """No memory."""
        return MemSet(False, List[String]())

    @staticmethod
    def all() -> MemSet:
        """Every memory."""
        return MemSet(True, List[String]())

    @staticmethod
    def these(var ms: List[String]) -> MemSet:
        """These memories, and no other."""
        return MemSet(False, ms^)

    def has(self, memory: StringSpan) -> Bool:
        """Whether the set holds `memory`: it lists it, or is every
        memory."""
        if self.every:
            return True
        for m in self.memories:
            if m == memory:
                return True
        return False

    def join(self, other: MemSet) -> MemSet:
        """The join of two sets (`MemSet.join`): every memory, if either is,
        and otherwise the memories of `self`, then each memory of `other`
        that `self` does not list."""
        if self.every or other.every:
            return MemSet.all()
        var out = self.memories.copy()
        for n in other.memories:
            if n not in out:
                out.append(n)
        return MemSet.these(out^)

    def sorted(self) -> MemSet:
        """The set with its memories in sorted order, each once."""
        if self.every:
            return MemSet.all()
        var ms = self.memories.copy()
        sort(ms)
        var out = List[String]()
        for m in ms:
            if len(out) == 0 or out[len(out) - 1] != m:
                out.append(m)
        return MemSet.these(out^)

    def write_to(self, mut writer: Some[Writer]):
        """Writes `*` for every memory, or the memories joined by `+`."""
        if self.every:
            writer.write("*")
            return
        for i in range(len(self.memories)):
            if i > 0:
                writer.write("+")
            writer.write(self.memories[i])


@fieldwise_init
struct Effects(Copyable, Equatable, Movable, Writable):
    """An op's set of effects. Each memory-named effect names the memories
    it touches; each other effect is there or not. The default is the empty
    set: the op is pure."""

    var reads: MemSet
    """The memories the op may read."""
    var writes: MemSet
    """The memories the op may write."""
    var allocates: MemSet
    """The memories in which the op may allocate or free."""
    var may_ub: Bool
    """The op may end in immediate UB."""
    var may_poison: Bool
    """On operands with no poison, a result of the op may be poison."""
    var observable: Bool
    """The op may add an event to the trace of the run."""
    var control: Bool
    """The op is a terminator."""

    def __init__(out self):
        """The empty set of effects, as funk's `Default` gives it: the op
        is pure."""
        self.reads = MemSet.none()
        self.writes = MemSet.none()
        self.allocates = MemSet.none()
        self.may_ub = False
        self.may_poison = False
        self.observable = False
        self.control = False

    @staticmethod
    def pure() -> Effects:
        """The empty set: the op is pure."""
        return Effects(
            MemSet.none(),
            MemSet.none(),
            MemSet.none(),
            False,
            False,
            False,
            False,
        )

    @staticmethod
    def all() -> Effects:
        """Every effect, on every memory: what an op declares when nothing
        narrower is known of it, as of an external call (`Effects.all`)."""
        return Effects(
            MemSet.all(), MemSet.all(), MemSet.all(), True, True, True, True
        )

    def join(self, other: Effects) -> Effects:
        """The join of two sets (`Effects.join`)."""
        return Effects(
            self.reads.join(other.reads),
            self.writes.join(other.writes),
            self.allocates.join(other.allocates),
            self.may_ub or other.may_ub,
            self.may_poison or other.may_poison,
            self.observable or other.observable,
            self.control or other.control,
        )

    def caller_view(self) -> Effects:
        """The effects as a caller of the op sees them
        (`Effects.callerView`): every effect but control."""
        var e = self.copy()
        e.control = False
        return e^

    def sorted(self) -> Effects:
        """The set with each set of memories in sorted order, each once."""
        var e = self.copy()
        e.reads = self.reads.sorted()
        e.writes = self.writes.sorted()
        e.allocates = self.allocates.sorted()
        return e^

    def write_to(self, mut writer: Some[Writer]):
        """Writes the set as the shared case files do: `pure`, or the
        effects joined by `,` in their order here, each memory-named one with
        its memories, such as `reads(*)` or `writes(a+b)`."""
        var words = List[String]()
        if self.reads.every or len(self.reads.memories) > 0:
            words.append(String("reads(", self.reads, ")"))
        if self.writes.every or len(self.writes.memories) > 0:
            words.append(String("writes(", self.writes, ")"))
        if self.allocates.every or len(self.allocates.memories) > 0:
            words.append(String("allocates(", self.allocates, ")"))
        if self.may_ub:
            words.append("may-ub")
        if self.may_poison:
            words.append("may-poison")
        if self.observable:
            words.append("observable")
        if self.control:
            words.append("control")
        if len(words) == 0:
            writer.write("pure")
            return
        for i in range(len(words)):
            if i > 0:
                writer.write(",")
            writer.write(words[i])
