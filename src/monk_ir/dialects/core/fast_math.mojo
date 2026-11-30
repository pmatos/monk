"""The fast-math flags of the float ops (`FastMath`, `splitFlags` in
`lean/Koan/Core/FloatOpText.lean`; ADR-2026-11-09-1549): the port of funk's
`dialects/core/fast_math.rs`.

`fcmp` and every float op of arithmetic may carry the flags `nnan`, `ninf`
and `nsz` before their other attributes, each as a word, at most once, in
the fixed order `fast_math_flags`: `%s: f32 = fadd nnan nsz round(rne) %a,
%b` and `%c: i1 = fcmp ninf olt %a, %b`. A flag out of order, written
twice, or after the op's other attributes does not decode.

`nnan` and `ninf` make a NaN or an infinite operand or result poison, so an
op with either may produce poison. `nsz` makes the sign of a zero result a
choice, a defined value, so it keeps the op pure. `contract` and `reassoc`
are reserved words: they decode, and validation rejects them, since M2's
optimizer decides them (`Op.Valid` in `lean/Koan/Core/Validation.lean`).
"""

from monk_ir.effects import Effects
from monk_ir.ir.attr import WORD, Attr


def fast_math_flags() -> List[String]:
    """The flags in their fixed order: the three that an op may carry, then
    the two reserved words (`FastMath.attrs`)."""
    return ["nnan", "ninf", "nsz", "contract", "reassoc"]


def reserved() -> List[String]:
    """The reserved words among `fast_math_flags`."""
    return ["contract", "reassoc"]


def is_flag(a: Attr) -> Bool:
    """Whether `a` is the word of one of `fast_math_flags`."""
    return a.kind() == WORD and a.text() in fast_math_flags()


@fieldwise_init
struct Flags(Copyable, Equatable, Movable):
    """The flags of a float op, read from the front of its attributes, and
    the attributes after them (`splitFlags`)."""

    var set: List[Bool]
    """Which of `fast_math_flags` the op carries, in their order."""
    var rest: List[Attr]
    """The op's other attributes."""

    @staticmethod
    def decode(op: String, attrs: List[Attr]) raises -> Flags:
        """Takes the flags from the front of `attrs`, each when it is the
        next attribute, in the order of `fast_math_flags`. The op's own
        attributes must come after them and hold no flag, or the op does not
        decode: `op` names it in the reason."""
        var flags = fast_math_flags()
        var set = List[Bool](length=len(flags), fill=False)
        var next = 0
        for i in range(len(flags)):
            if next < len(attrs) and attrs[next].is_word(flags[i]):
                set[i] = True
                next += 1
        var rest = List[Attr](attrs[next:])
        for a in rest:
            if is_flag(a):
                raise Error(
                    String(
                        op,
                        "'s fast-math flags come first, each at most once, in",
                        " the order ",
                        String(", ").join(flags),
                    )
                )
        return Flags(set^, rest^)

    def has(self, flag: String) -> Bool:
        """Whether the op carries `flag`, one of `fast_math_flags`."""
        var flags = fast_math_flags()
        for i in range(len(flags)):
            if self.set[i] and flags[i] == flag:
                return True
        return False

    def effects(self) -> Effects:
        """The effects of a float op with these flags: it may produce poison
        with `nnan` or `ninf`, and is pure otherwise (`Core.Op.effects`)."""
        var e = Effects.pure()
        e.may_poison = self.has("nnan") or self.has("ninf")
        return e^

    def after(self, why: String) -> String:
        """The reason `why` that the op's other attributes do not decode,
        which says that they are those after its flags when it carries
        any."""
        if True in self.set:
            return String(why, " (after its fast-math flags)")
        return why

    def check(self, op: String) raises:
        """Checks that the op carries no reserved word, or raises why it may
        not (`Op.Valid`)."""
        var flags = fast_math_flags()
        var words = reserved()
        var found = List[String]()
        for i in range(len(flags)):
            if self.set[i] and flags[i] in words:
                found.append(flags[i])
        if len(found) == 0:
            return
        raise Error(
            String(
                op,
                " carries ",
                String(" and ").join(found),
                ": contract and reassoc are reserved words, which M2's",
                " optimizer decides",
            )
        )


def effects_of(attrs: List[Attr]) -> Effects:
    """The effects of a float op whose attributes are `attrs`: those of its
    flags, or pure when they do not decode."""
    try:
        return Flags.decode("", attrs).effects()
    except:
        return Effects.pure()
