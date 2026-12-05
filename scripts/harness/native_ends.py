"""How the harness relates the end of a native run to koan-ref's
(docs/decisions/testing-and-harness.md#native-runs-report-memory).

Run with `--memory`, a built executable reports, after its values, every
global of the module: its name, memory, address and units
(docs/decisions/x86-64-backend-executable.md#reporting-memory). With a scripted world, the native test process
also reports the ordered handles that escaped to it and their final state.

The harness compares the two ends as `ends` does, by a one-to-one renaming
built from koan-ref's side. Public data symbols root the independently
reported native allocations at their linked addresses. A module function
is live at its linked address with zero units. A pointer of koan-ref's
into an allocation it lists, at offset O, is related to the native
allocation whose address plus O is the native pointer's address,
as the human ruled on 2026-11-22 (#46, Q2). Only the run's own addresses
are related to each other; none is compared with koan-ref's, since the spec
gives addresses that native code need not (pmatos/funk#232). A global is compared with
its source allocation unit by unit: a unit of bits as its byte, and the
fragment I of a pointer as byte I of the native address, read from the
pointer's whole bytes where koan-ref holds all its fragments in order.
What the harness cannot relate, such as a pointer with no provenance,
whose offset is koan-ref's address, makes the test invalid.
"""

import bisect
import re
from dataclasses import dataclass
from itertools import pairwise

import ends
from world_final import FinalRegions
from world_region import WorldRegion

# The x86-64 backend realises memories of 8-bit units and 64-bit
# little-endian pointers only, so a pointer takes 8 units, fragment I being
# byte I of its address.
POINTER_UNITS = 8
UNITS = re.compile(r"(?:[0-9a-f]{2}|zeros\((?:0|[1-9][0-9]*)\))*")
PIECE = re.compile(r"([0-9a-f]{2})|zeros\(([0-9]+)\)")


class Units:
    """A global's units as its report gives them, runs of bytes and of
    zeros, read one at a time without spelling out the zeros: a global may
    take 2^30 of them, and most runs compare none."""

    def __init__(self, pieces):
        self.starts = []
        self.pieces = []
        size = 0
        for p in pieces:
            n = p if isinstance(p, int) else len(p)
            if n:
                self.starts.append(size)
                self.pieces.append(p)
                size += n
        self.size = size

    def __len__(self) -> int:
        return self.size

    def __getitem__(self, i: int) -> int:
        if not 0 <= i < self.size:
            raise IndexError(i)
        k = bisect.bisect_right(self.starts, i) - 1
        p = self.pieces[k]
        return 0 if isinstance(p, int) else p[i - self.starts[k]]

    def __bytes__(self) -> bytes:
        return b"".join(bytes(p) for p in self.pieces)

    def __eq__(self, other) -> bool:
        return isinstance(other, (Units, bytes)) and bytes(self) == bytes(other)

    __hash__ = None


@dataclass(frozen=True)
class Global:
    """A global of the module as a native run reports it: its units are
    `bytes` or `Units`."""

    name: str
    memory: int
    address: int
    units: bytes | Units
    exported: bool = False
    kind = "global"


@dataclass(frozen=True)
class Function:
    """A koan function occupies zero units in memory 0."""

    name: str
    address: int
    kind = "function"
    memory = 0
    units = b""


def read_units(text: str) -> Units | None:
    """The units of a global's `units` text: two hexadecimal digits a byte,
    and `zeros(N)` for N zero bytes; or None when it is not such a text."""
    if UNITS.fullmatch(text) is None:
        return None
    pieces = []
    for m in PIECE.finditer(text):
        if m.group(1) is None:
            pieces.append(int(m.group(2)))
        elif pieces and isinstance(pieces[-1], bytearray):
            pieces[-1].append(int(m.group(1), 16))
        else:
            pieces.append(bytearray([int(m.group(1), 16)]))
    return Units(pieces)


class Unrelated(Exception):
    """A part of koan-ref's end that the harness cannot relate to the
    native run, so the test proves nothing."""


class _Native(ends.Renaming):
    def __init__(
        self, source: ends.End, allocations: tuple[Global | Function, ...], escaped
    ):
        self.allocations = {(g.memory, i): g for i, g in enumerate(allocations)}
        roots = []
        for g in escaped:
            if g.kind in ("global", "function"):
                # The module object and memory report establish ownership of
                # static addresses independently of the observer.
                matches = [
                    t
                    for t, v in self.allocations.items()
                    if v.kind == g.kind
                    and v.memory == g.memory
                    and v.address == g.address
                    and len(v.units) == g.size
                ]
                if len(matches) != 1:
                    raise Unrelated(f"escaped {g.name} has no unique module allocation")
                t = matches[0]
                v = self.allocations[t]
                if not g.live or any(a != b for a, b in zip(v.units, g.units)):
                    raise ValueError(
                        f"escaped {g.name} disagrees with the final module report"
                    )
            else:
                t = (g.memory, len(self.allocations))
                self.allocations[t] = g
            roots.append(t)
        if escaped:
            # Distinct live allocations with storage cannot share bytes. A
            # stack slot or a heap address can be reused after its lifetime.
            spans = []
            for v in self.allocations.values():
                if isinstance(v, WorldRegion) and not v.live:
                    continue
                size = v.size if isinstance(v, WorldRegion) else len(v.units)
                if size:
                    spans.append((v.memory, v.address, v.address + size))
            spans.sort()
            for left, right in pairwise(spans):
                if left[0] == right[0] and left[2] > right[1]:
                    raise ValueError(
                        f"live native allocations overlap at {right[1]:#x}"
                    )
        memory = tuple(
            ends.Alloc(g.memory, i, g.kind, g.align, g.size, g.live)
            if isinstance(g, WorldRegion)
            else ends.Alloc(g.memory, i, g.kind, 0, len(g.units), True)
            for (_, i), g in self.allocations.items()
        )
        exported = tuple(
            (g.name, key)
            for key, g in self.allocations.items()
            if isinstance(g, Global) and g.exported
        )
        super().__init__(
            source,
            ends.End(escaped=tuple(roots), memory=memory, globals=exported),
        )
        # Fragments whose pointer's allocation was not yet renamed.
        self.later = []

    def image(self, s, offset, got):
        """The allocation whose address plus `offset` is the address `got`.
        when several are, one already renamed from `s`, else one of `s`'s
        kind and size that nothing is renamed into."""
        if ends.DECIMAL.fullmatch(got) is None:
            return None
        address = int(got) % 2**64
        found = [
            t
            for t, g in self.allocations.items()
            if t[0] == s[0] and (g.address + offset) % 2**64 == address
        ]
        if not found:
            return None
        source = self.source[s]
        for pick in (
            lambda t: self.forward.get(s) == t,
            lambda t: (
                t not in self.backward
                and self.target[t].kind == source.kind
                and self.target[t].size == source.size
            ),
            lambda t: t not in self.backward,
        ):
            for t in found:
                if pick(t):
                    return t
        return found[0]

    def pointer(self, memory, want, got, where):
        if want.startswith("ptr(none,"):
            raise Unrelated(
                f"{where} is {want}, a pointer with no provenance, whose offset"
                " is koan-ref's address"
            )
        return super().pointer(memory, want, got, where)

    def fields(self, a, b, t, name):
        if a.kind is None:
            raise Unrelated(f"{name} is an id that koan-ref's memory never made")
        why = super().fields(a, b, t, name, ("kind", "size", "live"))
        if why is not None:
            return why
        g = self.allocations[t]
        if isinstance(g, WorldRegion) and g.align != a.align:
            return f"{name} has align {a.align}, and the target reports {g.align}"
        if a.align and g.address % a.align:
            return (
                f"{name} has align {a.align}, and the target's {g.kind} {g.name}"
                f" is at {g.address}"
            )
        return None

    def units(self, a, t, name):
        g = self.allocations[t]
        for p, want in enumerate(a.units):
            where = f"unit {p} of {name}"
            got = g.units[p]
            frag = ends.FRAGMENT.fullmatch(want)
            if frag is None:
                if want not in (ends.POISON, f"0x{got:02x}"):
                    return (
                        f"{where} is 0x{got:02x} in the target's {g.name}, not {want}"
                    )
                continue
            why = self.fragment(a, g, p, frag.groups(), where)
            if why is not None:
                return why
        return None

    def fragment(self, a, g, p, parts, where) -> str | None:
        """Compares the byte `p` of the native global `g` with the fragment
        `parts`, `(memory, alloc, offset, index)`, at `p` of `a`."""
        memory, alloc, offset, index = parts
        if alloc == "none":
            raise Unrelated(
                f"{where} is a part of ptr(none, {offset}), a pointer with no"
                " provenance, whose bytes are koan-ref's address"
            )
        s = self.reached(int(memory), alloc)
        if s is None:
            return None
        start = p - int(index)
        held = a.units[max(start, 0) : start + POINTER_UNITS]
        mine = [
            f"frag({memory}, ptr({alloc}, {offset}), {i})" for i in range(POINTER_UNITS)
        ]
        if start >= 0 and list(held) == mine:
            if int(index) != 0:
                return None
            native = bytes(g.units[j] for j in range(p, p + POINTER_UNITS))
            address = int.from_bytes(native, "little")
            return self.pointer(
                int(memory), f"ptr({alloc}, {offset})", str(address), where
            )
        if s not in self.forward:
            self.later.append((s, int(offset), int(index), g.units[p], where))
            return None
        return self.byte(s, int(offset), int(index), g.units[p], where)

    def byte(self, s, offset, index, got, where) -> str | None:
        """Checks that the native byte `got` is byte `index` of the address
        of `s`'s image plus `offset`."""
        g = self.allocations[self.forward[s]]
        want = ((g.address + offset) % 2**64 >> (8 * index)) & 0xFF
        if got != want:
            return (
                f"{where} is 0x{got:02x}, not byte {index} of the address of"
                f" the target's {g.name} plus {offset}"
            )
        return None

    def rest(self) -> str | None:
        """Checks the fragments left for later, once the renaming is built."""
        for s, offset, index, got, where in self.later:
            if s not in self.forward:
                raise Unrelated(
                    f"{where} is a part of a pointer whose allocation the harness"
                    " cannot relate to a native allocation"
                )
            why = self.byte(s, offset, index, got, where)
            if why is not None:
                return why
        return None


def refined(
    source: ends.End,
    want,
    allocations: tuple[Global | Function, ...],
    got,
    types,
    *,
    escaped=(),
) -> tuple[str, bool] | None:
    """Why the native run's end, its returned values `got` and the native
    `allocations`, does not refine koan-ref's end `source`, with the
    values `want`: the reason, and whether it makes the test invalid rather
    than failed. None when it refines. `types` are the result types; only
    pointer values and memory are compared here."""
    try:
        if isinstance(escaped, FinalRegions):
            why = escaped.refined(source, want, allocations, got, types)
        else:
            r = _Native(source, allocations, escaped)
            why = r.refined(want, got, types) or r.rest()
    except Unrelated as e:
        return f"{e}, so the test proves nothing", True
    except ValueError as e:
        return str(e), False
    return None if why is None else (why, False)
