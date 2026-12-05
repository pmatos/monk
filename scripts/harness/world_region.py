"""The native state of a single escaped allocation at an observation boundary."""

from dataclasses import dataclass, replace


@dataclass(frozen=True)
class WorldRegion:
    """An allocation measured by the native world, including retired storage."""

    memory: int
    address: int
    size: int
    align: int
    kind: str
    live: bool
    units: bytes

    fragments: tuple[tuple[int, str], ...] = ()

    @property
    def name(self):
        return f"{self.kind} at 0x{self.address:x}"

    def seen(self):
        units = [hex(b) for b in self.units]
        for i, unit in self.fragments:
            units[i] = unit
        return units


def append_region(fields, handles):
    if len(fields) not in (8, 9):
        raise ValueError("malformed handle record")
    _, h, memory, base, size, align, kind, live, *rest = fields
    data = bytes.fromhex(rest[0]) if rest else b""
    n, a = int(size), int(align)
    if (
        int(h) != len(handles)
        or live not in ("0", "1")
        or n < 0
        or a < 1
        or a & (a - 1)
        or len(data) != (n if live == "1" else 0)
        or kind not in ("global", "heap", "stack", "function")
    ):
        raise ValueError("invalid native region")
    handles.append(
        WorldRegion(int(memory), int(base, 16), n, a, kind, live == "1", data)
    )


def read_regions(fields, advance):
    """Check all fragment addresses after collecting forward-referenced handles."""
    handles = []
    fragments = []
    while fields[0] == "H":
        append_region(fields, handles)
        h = len(handles) - 1
        fields = advance()
        current = []
        while fields[0] == "F":
            if len(fields) not in (4, 7) or fields[1] != str(h):
                raise ValueError("malformed fragment record")
            pos = int(fields[2])
            if (
                not 0 <= pos < len(handles[h].units)
                or current
                and pos <= current[-1][0]
            ):
                raise ValueError("native fragment outside its region or out of order")
            if fields[3:] == ["poison"]:
                unit = "poison"
            elif len(fields) == 7:
                mem, target, offset, index = fields[3:]
                if (
                    not mem.isdecimal()
                    or not index.isdecimal()
                    or not (target == "none" or target.isdecimal())
                ):
                    raise ValueError("invalid native fragment")
                unit = f"frag({int(mem)},{target},{int(offset)},{int(index)})"
                fragments.append((h, pos, int(mem), target, int(offset), int(index)))
            else:
                raise ValueError("invalid native fragment projection")
            current.append((pos, unit))
            fields = advance()
        if current:
            handles[h] = replace(handles[h], fragments=tuple(current))
    for h, pos, mem, target, off, index in fragments:
        base = 0
        if target != "none":
            i = int(target)
            if i >= len(handles) or not handles[i].live or handles[i].memory != mem:
                raise ValueError("native fragment refers to an absent allocation")
            base = handles[i].address
        byte = 0 if index >= 8 else ((base + off) >> (8 * index)) & 255
        if handles[h].units[pos] != byte:
            raise ValueError("native fragment and machine byte disagree")
    return handles, fields
