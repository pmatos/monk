"""Replace observed volatile acts by the moves that the machine made.

A scripted build brackets each volatile access's real moves with ELF labels
and an absolute symbol, 256 * write + bytes. volatile_tracer.c watches the
accessed bytes with debug registers between the labels and reports each
trapping move. world_volatile.c reports which site and address each
observed act used. A dropped move leaves its act out of the trace, a
repeated one repeats it, and the usual judgement against koan-ref fails.
"""

import re
from dataclasses import dataclass

SYMBOL = re.compile(
    r"([0-9a-fA-F]+) ([tTaA]) __monk_volatile_(\d+)_(\d+)_(begin|end|access)"
)
KINDS = {"volatile-load": 0, "volatile-store": 1}


@dataclass(frozen=True)
class Site:
    key: tuple[int, int]
    begin: int
    end: int
    access: int

    def line(self):
        return (
            f"{self.key[0]} {self.key[1]} {self.begin:x} {self.end:x} {self.access}\n"
        )


@dataclass(frozen=True)
class Visit:
    key: tuple[int, int]
    address: int
    moves: int


@dataclass(frozen=True)
class Request:
    key: tuple[int, int]
    write: int
    address: int
    size: int


def sites(symbols):
    """The labelled sites in `nm -n` output, each with its access symbol."""
    parts = {}
    for line in symbols:
        if match := SYMBOL.fullmatch(line.strip()):
            address, kind, function, index, part = match.groups()
            if (part == "access") != (kind in "aA"):
                raise ValueError(
                    f"volatile site symbol of the wrong kind: {line.strip()}"
                )
            pair = parts.setdefault((int(function), int(index)), {})
            if part in pair:
                raise ValueError(f"duplicate volatile site symbol {line.strip()}")
            pair[part] = int(address, 16)
    result = []
    for key, pair in sorted(parts.items()):
        if set(pair) != {"begin", "end", "access"} or pair["end"] < pair["begin"]:
            raise ValueError(f"incomplete volatile site {key}")
        access = pair["access"]
        if access >> 8 not in (0, 1) or (access & 0xFF) not in (1, 2, 4, 8, 16):
            raise ValueError(f"volatile site {key} has an invalid access {access}")
        result.append(Site(key, pair["begin"], pair["end"], access))
    return result


def visits(lines):
    """Read volatile_tracer's evidence: each visit and its trapping moves."""
    result, open_site, moves = [], None, 0
    for line in lines:
        fields = line.split()
        if not fields:
            continue
        if fields[0] == "site" and len(fields) == 4 and open_site is None:
            open_site = ((int(fields[1]), int(fields[2])), int(fields[3], 16))
            moves = 0
        elif fields[0] == "move" and len(fields) == 2 and open_site is not None:
            moves += 1
        elif fields[0] == "end" and len(fields) == 3 and open_site is not None:
            key, address = open_site
            if key != (int(fields[1]), int(fields[2])):
                raise ValueError(f"volatile site {key} ends as another")
            result.append(Visit(key, address, moves))
            open_site = None
        else:
            raise ValueError(f"invalid volatile evidence {line.strip()!r}")
    if open_site is not None:
        raise ValueError(f"volatile site {open_site[0]} did not reach its end")
    return result


def requests(lines):
    """Read the sites and addresses that world_volatile.c observed."""
    result = []
    for line in lines:
        function, index, write, address, size = line.split()
        if write not in ("0", "1") or int(size) not in (1, 2, 4, 8, 16):
            raise ValueError(f"invalid volatile request {line.strip()}")
        result.append(
            Request(
                (int(function), int(index)), int(write), int(address, 16), int(size)
            )
        )
    return result


def witnessed(trace, physical, observed):
    """The trace with each volatile act repeated as often as its moves ran.

    Each visit to a site is matched with the observer's request at the same
    point. Its moves must be a whole number of accesses: one move, or two for
    a 16-byte value. Nested callback traces are walked in execution order.
    """
    visits_it, requests_it = iter(physical), iter(observed)
    result = []
    pending = [(iter(trace), result)]
    while pending:
        source, destination = pending[-1]
        act = next(source, None)
        if act is None:
            pending.pop()
            continue
        kind = act["event"]["kind"]
        if kind not in KINDS:
            if "callbacks" in act:
                children, copied = [], []
                for callback in act["callbacks"]:
                    nested = []
                    copied.append(dict(callback, trace=nested))
                    children.append((iter(callback["trace"]), nested))
                destination.append(dict(act, callbacks=copied))
                pending.extend(reversed(children))
            else:
                destination.append(act)
            continue
        visit, request = next(visits_it, None), next(requests_it, None)
        if visit is None or request is None:
            raise ValueError("a volatile act has no watched site")
        if (visit.key, visit.address) != (request.key, request.address):
            raise ValueError(
                f"volatile site {request.key} at {request.address:#x} was watched "
                f"as site {visit.key} at {visit.address:#x}"
            )
        if request.write != KINDS[kind]:
            raise ValueError(f"volatile site {visit.key} reports the other direction")
        per_access = 2 if request.size == 16 else 1
        if visit.moves % per_access:
            raise ValueError(f"volatile site {visit.key} moves part of its value")
        destination.extend([act] * (visit.moves // per_access))
    if next(visits_it, None) is not None or next(requests_it, None) is not None:
        raise ValueError("a watched volatile site has no observed act")
    return result
