"""The parallel move of a branch's block arguments.

A branch passes values to its successor's arguments all at once:
`br ^loop(%b, %a)` from `^loop(%a, %b)` swaps them. Each value has a
slot of its own (`docs/decisions/x86-64-backend.md#frames-and-slots`),
so the branch copies slots into slots, and a copy must not overwrite a
slot that a later copy still reads. `sequence` orders the copies so
that none does, and breaks each cycle of them, such as a swap or a
rotation, with one scratch register.
"""

comptime Slot = Copyable & Equatable & Writable & Deinitable
"""What a parallel move moves between: a slot, or in the tests a number."""


__union Src[T: Slot](Copyable, Equatable, Movable, Writable):
    """Where a copy reads its value: a slot, or the scratch register that
    holds the value a cycle's first slot had."""

    case at(Self.T)
    """A slot."""
    case temp()
    """The scratch register."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the source, as a test's message shows it."""
        match self:
            case .at(s):
                writer.write("At(", s, ")")
            case .temp():
                writer.write("Temp")


__union Step[T: Slot](Copyable, Equatable, Movable, Writable):
    """One step of a parallel move done in sequence."""

    case copy(Tuple[Src[Self.T], Self.T])
    """Copy the value at the source into the slot."""
    case save(Self.T)
    """Save the value of the slot in the scratch register."""

    def write_to(self, mut writer: Some[Writer]):
        """Writes the step, as a test's message shows it."""
        match self:
            case .copy(c):
                writer.write("Copy(", c[0], ", ", c[1], ")")
            case .save(d):
                writer.write("Save(", d, ")")


def sequence[T: Slot](moves: List[Tuple[T, T]]) -> List[Step[T]]:
    """The steps that give each destination of `moves`, a list of
    `(destination, source)` pairs, the value its source had before the
    first step. The destinations must be distinct; a source may feed several
    of them, and a destination may be the source of another pair.

    A pair whose destination is its source needs no step. Then, as long as
    pairs remain, one whose destination no other pair still reads is
    copied. When none is left, every remaining destination is read by
    exactly one remaining pair: the pairs form cycles, and nothing reads the
    scratch register. The first destination is saved in it, and the pairs
    that read that slot read the register instead, which opens its cycle."""
    var pending = List[Tuple[T, Src[T]]]()
    for m in moves:
        if m[0] != m[1]:
            pending.append((m[0].copy(), Src[T].at(m[1].copy())))
    var steps = List[Step[T]](capacity=len(pending) + 1)
    while len(pending) > 0:
        var found: Optional[Int] = None
        for i in range(len(pending)):
            var read = False
            for p in pending:
                if p[1] == Src[T].at(pending[i][0].copy()):
                    read = True
                    break
            if not read:
                found = i
                break
        if found:
            var p = pending.pop(found.value())
            steps.append(Step[T].copy((p[1].copy(), p[0].copy())))
        else:
            var d = pending[0][0].copy()
            steps.append(Step[T].save(d.copy()))
            for i in range(len(pending)):
                if pending[i][1] == Src[T].at(d.copy()):
                    pending[i] = (pending[i][0].copy(), Src[T].temp())
    return steps^
