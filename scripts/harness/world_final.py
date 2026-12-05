"""Cross-check terminal pointer witnesses against the executable and its actual bytes."""

from dataclasses import dataclass, field
from itertools import pairwise

import ends

MASK = (1 << 64) - 1


@dataclass
class Allocation:
    memory: int
    address: int
    size: int
    align: int
    kind: str
    live: bool
    handle: int | None
    private_bytes: bytes
    global_ordinal: int | None = None
    fragments: dict = field(default_factory=dict)


def optional(word):
    if word == "none":
        return None
    if not word.isdecimal():
        raise ValueError("invalid native allocation id")
    return int(word)


def offset(word):
    n = int(word)
    if str(n) != word:
        raise ValueError("invalid native pointer offset")
    return n


class FinalRegions(tuple):
    """Regions in handle order plus independent identities for all terminal pointers."""

    def __new__(cls, handles, regions, results):
        self = super().__new__(cls, handles)
        self.regions = regions
        self.results = results
        return self

    def pointer(self, memory, target, delta):
        if target is None:
            base = 0
            name = "none"
        else:
            if target >= len(self.regions) or self.regions[target].memory != memory:
                raise ValueError("native pointer names no allocation in its memory")
            base = self.regions[target].address
            name = str(target)
        return (base + delta) & MASK, f"ptr({name}, {delta})"

    def world_fragment(self, memory, target, delta, index):
        h = "none"
        if target is not None:
            r = self.regions[target]
            if not r.live or r.handle is None:
                return "poison"
            h = str(r.handle)
        return f"frag({memory},{h},{delta},{index})"

    def refined(self, source, want, linked, got, types):
        # The object and ELF name the static allocations; the observer supplies
        # their shape and shadow. Match each static definition exactly once.
        globals_ = [g for g in linked if g.kind == "global"]
        remaining_globals = set(range(len(globals_)))
        functions = {g.address: g for g in linked if g.kind == "function"}
        roots = [None] * len(self)
        memory = []
        exported = []
        spans = []
        for i, r in enumerate(self.regions):
            raw = r.private_bytes
            if r.kind == "global":
                # Zero-size globals can share a machine address. The module
                # object lists globals in the order of its actual report table.
                if r.global_ordinal not in remaining_globals or not r.live:
                    raise ValueError("native global has no unique module table entry")
                remaining_globals.remove(r.global_ordinal)
                g = globals_[r.global_ordinal]
                if (r.memory, r.address) != (g.memory, g.address):
                    raise ValueError(
                        "native global disagrees with its module table entry"
                    )
                raw = g.units
                if g.exported:
                    exported.append((g.name, (r.memory, i)))
            elif r.kind == "function":
                if r.memory or not r.live or r.address not in functions:
                    raise ValueError("native function has no unique linked definition")
                raw = functions.pop(r.address).units
            if r.handle is not None:
                if r.handle >= len(roots) or roots[r.handle] is not None:
                    raise ValueError(
                        "native allocation has an invalid or repeated handle"
                    )
                roots[r.handle] = (r.memory, i)
                h = self[r.handle]
                if (r.memory, r.address, r.size, r.align, r.kind, r.live) != (
                    h.memory,
                    h.address,
                    h.size,
                    h.align,
                    h.kind,
                    h.live,
                ):
                    raise ValueError(
                        "final native handle disagrees with its allocation"
                    )
                if r.kind == "global" and (
                    len(raw) != len(h.units)
                    or any(a != b for a, b in zip(raw, h.units))
                ):
                    raise ValueError(
                        "escaped global bytes disagree with the module report"
                    )
                raw = h.units
            if len(raw) != (r.size if r.live else 0):
                raise ValueError(
                    "native final allocation disagrees with its physical size"
                )
            if r.live and r.size:
                spans.append((r.memory, r.address, r.address + r.size))
            pieces = {}
            seen = {}
            for pos, (mem, target, off, index) in r.fragments.items():
                addr, spelling = self.pointer(mem, target, off)
                byte = 0 if index >= 8 else addr >> (index * 8) & 255
                if raw[pos] != byte:
                    raise ValueError(
                        "native final fragment disagrees with its physical byte"
                    )
                pieces[pos] = f"frag({mem}, {spelling}, {index})"
                if r.handle is not None:
                    seen[pos] = self.world_fragment(mem, target, off, index)
            if r.handle is not None and dict(self[r.handle].fragments) != seen:
                raise ValueError(
                    "final fragment projection disagrees with its allocation"
                )
            memory.append(
                ends.Alloc(
                    r.memory, i, r.kind, r.align, r.size, r.live, Units(raw, pieces)
                )
            )
        if None in roots or remaining_globals or functions:
            raise ValueError(
                "native final allocation table omits a handle or module definition"
            )
        spans.sort()
        if any(a[0] == b[0] and a[2] > b[1] for a, b in pairwise(spans)):
            raise ValueError("live native allocations overlap")
        actual = list(got)
        for i, (word, ty) in enumerate(zip(got, types)):
            mem = ends.pointer_memory(ty)
            if mem is not None:
                actual[i] = "poison"
                if i in self.results:
                    m, observed, target, off = self.results[i]
                    bits, actual[i] = self.pointer(m, target, off)
                    if mem != m or bits != observed or bits != int(word) & MASK:
                        raise ValueError(
                            "native pointer result disagrees with the entry result"
                        )
            elif i in self.results:
                raise ValueError("numeric native result has pointer provenance")
        if any(i >= len(got) for i in self.results):
            raise ValueError("native pointer result is outside the return signature")
        target = ends.End(
            escaped=tuple(roots), memory=tuple(memory), globals=tuple(exported)
        )
        return ends.Renaming(source, target).refined(want, actual, types)


class Units:
    """Spell only the bytes the refinement judgement reaches."""

    def __init__(self, raw, fragments):
        self.raw = raw
        self.fragments = fragments

    def __getitem__(self, i):
        if i in self.fragments:
            return self.fragments[i]
        return f"0x{self.raw[i]:02x}"


def read(handles, header, advance, eof):
    regions = []
    results = {}
    if len(header) != 2 or not header[1].isdecimal():
        raise ValueError("invalid native allocation table length")
    fields = advance()
    while fields[0] == "I":
        if len(fields) not in (10, 11) or fields[1] != str(len(regions)):
            raise ValueError("invalid native allocation record")
        _, _, mem, base, size, align, kind, live, h, ordinal, *extra = fields
        address, n, a = int(base, 16), int(size), int(align)
        if (
            kind not in ("global", "heap", "stack", "function")
            or live not in ("0", "1")
            or n < 0
            or a <= 0
            or a & (a - 1)
            or address % a
            or not 0 <= address <= MASK
        ):
            raise ValueError("invalid native allocation shape")
        r = Allocation(
            int(mem),
            address,
            n,
            a,
            kind,
            live == "1",
            optional(h),
            bytes.fromhex(extra[0]) if extra else b"",
            optional(ordinal),
        )
        if (kind == "global") != (r.global_ordinal is not None):
            raise ValueError("native allocation has an invalid global table ordinal")
        regions.append(r)
        fields = advance()
        while fields[0] == "G":
            if len(fields) != 7 or fields[1] != str(len(regions) - 1):
                raise ValueError("invalid native terminal fragment record")
            pos, m, target, off, index = fields[2:]
            p = int(pos)
            if (
                not r.live
                or not 0 <= p < n
                or p in r.fragments
                or not index.isdecimal()
            ):
                raise ValueError("invalid native terminal fragment position")
            r.fragments[p] = int(m), optional(target), offset(off), int(index)
            fields = advance()
    while fields[0] == "V":
        if len(fields) != 6 or not fields[1].isdecimal() or int(fields[1]) in results:
            raise ValueError("invalid native terminal result record")
        i, m, bits, target, off = fields[1:]
        results[int(i)] = int(m), int(bits, 16), optional(target), offset(off)
        fields = advance()
    if fields != [eof] or len(regions) != int(header[1]):
        raise ValueError("incomplete native final allocation table")
    return FinalRegions(handles, regions, results)
