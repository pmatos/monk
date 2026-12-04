"""Canonical spellings and widths of values reported by the reference and native runners."""

import re

import float_text

DECIMAL = re.compile(r"-?(0|[1-9][0-9]*)")
POINTER = re.compile(r"ptr\((none|[0-9]+), (-?[0-9]+)\)")
POINTER_TYPE = re.compile(r"ptr(?:\(([0-9]+)\))?")

INT_TYPE = re.compile(r"i([1-9][0-9]*)")
FLOAT_TYPE = re.compile(r"float\(([0-9]+), ([0-9]+)\)")
# The float formats with an alias, as `(e, m)` (ADR-2026-11-11-0951).
FLOAT_ALIASES = {
    "f16": (5, 10),
    "bf16": (8, 7),
    "f32": (8, 23),
    "f64": (11, 52),
    "f128": (15, 112),
}


def float_format(ty: str) -> tuple[int, int] | None:
    """`(e, m)` for the float type `float<e,m>`, by its alias or as
    `float(e, m)`, and None for any other type."""
    fmt = FLOAT_ALIASES.get(ty)
    if fmt is None:
        f = FLOAT_TYPE.fullmatch(ty)
        if f is None:
            return None
        fmt = int(f.group(1)), int(f.group(2))
    return fmt


def bits_of(ty: str) -> tuple[int, bool] | None:
    """The bits of a value of `ty`, and whether it is an integer type: `N`
    for `iN`, and `1 + e + m` for `float<e,m>`. None for any other type,
    such as `ptr`, whose values are pointers, not bits."""
    m = INT_TYPE.fullmatch(ty)
    if m is not None:
        return int(m.group(1)), True
    fmt = float_format(ty)
    if fmt is None:
        return None
    return 1 + fmt[0] + fmt[1], False


def is_value(spelling: str, ty: str) -> bool:
    """Whether `spelling` is a value of type `ty`, spelled as a constant."""
    b = bits_of(ty)
    if b is None:
        return False
    width, is_int = b
    if not is_int:
        # A float is the one float literal of its bits (ADR-2026-11-11-1438).
        e, m = float_format(ty)
        return float_text.decode(e, m, spelling) is not None
    if width == 1:
        return spelling in ("true", "false")
    if DECIMAL.fullmatch(spelling) is None or spelling == "-0":
        return False
    digits = len(spelling.lstrip("-"))
    if digits > width:
        return False
    bound = 1 << (width - 1)
    return -bound <= int(spelling) < bound


def pointer_memory(ty: str) -> int | None:
    """The memory of the pointer type `ty`: 0 for `ptr`, N for `ptr(N)`;
    None for any other type."""
    m = POINTER_TYPE.fullmatch(ty)
    if m is None:
        return None
    return int(m.group(1) or 0)
