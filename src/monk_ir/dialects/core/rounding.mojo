"""The rounding mode of a float op that rounds (`RoundingMode` in
`lean/Koan/Core/Rounding.lean`, `decodeRound` in
`lean/Koan/Core/RoundingText.lean`, its rule in `Op.Valid`;
ADR-2026-11-11-1801): the port of funk's `dialects/core/rounding.rs`.

An op that rounds writes its mode as one attribute, `round(MODE)`, with
MODE one of `rounding_modes`, IEEE 754's five rounding-direction attributes.
Every mode decodes, and validation accepts only `round(rne)`, round to
nearest even: the other modes are hooks in the format (the human's ruling of
2026-11-15 on pmatos/funk#229). An op that does not round takes no attribute.
"""

from monk_ir.ir.attr import APP, WORD, Attr


def rounding_modes() -> List[String]:
    """The rounding modes, as words (`RoundingMode.word`): IEEE 754's five
    rounding-direction attributes. Validation accepts only `rne`."""
    return ["rne", "rna", "rtp", "rtn", "rtz"]


def round_mode(a: Attr) -> Optional[String]:
    """The mode of `a` when it is `round(MODE)` with MODE one of
    `rounding_modes`."""
    if a.kind() != APP or a.arg_count() != 1:
        return None
    var m = a.arg(0)
    if (
        a.text() == "round"
        and m.kind() == WORD
        and m.text() in rounding_modes()
    ):
        return m.text()
    return None


def decode_rounding(op: String, rounds: Bool, attrs: List[Attr]) raises:
    """Checks that the attributes of the float op `op` are one rounding
    mode, `round(MODE)`, when it rounds and none when it does not, or raises
    why they are not."""
    var spelled = List[String]()
    for m in rounding_modes():
        spelled.append(String("round(", m, ")"))
    var modes = String(", ").join(spelled)
    if rounds:
        if len(attrs) == 1 and round_mode(attrs[0]):
            return
        if len(attrs) == 1 and attrs[0].is_app("round"):
            raise Error(
                String(
                    op, "'s rounding mode is one of ", modes, ", not ", attrs[0]
                )
            )
        if len(attrs) == 0:
            raise Error(
                String(
                    op,
                    " has one attribute, its rounding mode, one of ",
                    modes,
                    ", and has none",
                )
            )
        if len(attrs) == 1:
            raise Error(
                String(
                    op,
                    "'s attribute is its rounding mode, one of ",
                    modes,
                    ", not ",
                    attrs[0],
                )
            )
        raise Error(
            String(
                op,
                " has one attribute, its rounding mode, one of ",
                modes,
                ", not ",
                len(attrs),
            )
        )
    if len(attrs) == 0:
        return
    raise Error(String(op, " does not round and takes no attributes"))


def check_rounding(op: String, attrs: List[Attr]) raises:
    """Checks that the float op `op`, which rounds, rounds to nearest even,
    `round(rne)`, the one mode M1 accepts (`Op.Valid`)."""
    for a in attrs:
        var m = round_mode(a)
        if not m:
            continue
        if m.value() != "rne":
            raise Error(
                String(
                    op,
                    " rounds to nearest even in M1, round(rne), not round(",
                    m.value(),
                    "): the other rounding modes are hooks",
                )
            )
        return
