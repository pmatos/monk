"""The renames that carry funk's text into monk (#1): funk becomes monk and
fir becomes koan, in every case and inside longer names, such as FirSpec,
fir-ref, firspec, FIR_REF and __funk_rt_out. Words that only contain the
letters, such as first, confirm and fires, stay as they are. to_funk()
undoes to_monk(), and the parity check uses to_monk() on funk's output.
"""

import re

# A name part starts where no letter comes before it, or after an escape
# such as \n or \t, or after the L of an assembler label (.Lfunk_libc).
_START = r"(?:(?<![A-Za-z])|(?<=\\[nt])|(?<=\.L))"

# What may follow: no letter, a capital that starts the next part (FirSpec,
# firRef), or one of the lowercase tails that funk glues on.
_FIR_TAIL = r"(?=[^A-Za-z]|[A-Z]|spec|text|s(?![A-Za-z])|$)"
_FIR_UPPER_TAIL = r"(?=[^A-Za-z]|SPEC|$)"
_FUNK_TAIL = r"(?=[^a-z]|$)"

_TO_MONK = [
    (re.compile(_START + r"fir" + _FIR_TAIL), "koan"),
    (re.compile(_START + r"Fir" + _FIR_TAIL), "Koan"),
    (re.compile(_START + r"FIR" + _FIR_UPPER_TAIL), "KOAN"),
    (re.compile(_START + r"funk" + _FUNK_TAIL), "monk"),
    (re.compile(_START + r"Funk" + _FUNK_TAIL), "Monk"),
    (re.compile(_START + r"FUNK" + _FUNK_TAIL), "MONK"),
]

_TO_FUNK = [
    (re.compile(_START + r"koan" + _FIR_TAIL), "fir"),
    (re.compile(_START + r"Koan" + _FIR_TAIL), "Fir"),
    (re.compile(_START + r"KOAN" + _FIR_UPPER_TAIL), "FIR"),
    (re.compile(_START + r"monk" + _FUNK_TAIL), "funk"),
    (re.compile(_START + r"Monk" + _FUNK_TAIL), "Funk"),
    (re.compile(_START + r"MONK" + _FUNK_TAIL), "FUNK"),
]


def _apply(rules, text):
    for pattern, new in rules:
        text = pattern.sub(new, text)
    return text


def to_monk(text: str) -> str:
    """funk's text with funk's and fir's names renamed."""
    return _apply(_TO_MONK, text)


def to_funk(text: str) -> str:
    """The inverse of to_monk(), for text that names no koan or monk of its own."""
    return _apply(_TO_FUNK, text)
