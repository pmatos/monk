"""Supply the test observer with actual linked function addresses and global shapes."""

import re
import struct
import subprocess
from functools import cached_property
from pathlib import Path

import koantext
from native_ends import Function
from native_symbols import Executable, link_name, linked_name, symbols

# A declaration's linked address: its stub, or a variadic declaration's
# canonical address, which a `_v` stub's longer name never matches.
STUB = re.compile(r"__monk_world_(?:call|addr)_((?:[0-9a-f]{2})*)")


class WorldImage(Executable):
    """The scripted executable also owns a stable private stub for each callable import."""

    @cached_property
    def functions(self):
        ordinary = super().functions
        if isinstance(ordinary, str):
            return ordinary
        try:
            needed = {
                name
                for name, _, binding, _, section in symbols(
                    Path(str(self.path) + ".o"), STUB.fullmatch
                )
                if binding == "U" and section == "*UND*"
            }
            functions = {f.name: f.address for f in ordinary}
            for stub, addr, binding, kind, section in symbols(
                self.path, STUB.fullmatch
            ):
                if stub not in needed:
                    continue
                if binding not in ("T", "t") or kind != "FUNC" or section != ".text":
                    raise ValueError(f"{stub} is not a linked function definition")
                raw = bytes.fromhex(STUB.fullmatch(stub)[1]).decode("utf-8")
                name = linked_name(raw)
                if name in functions:
                    raise ValueError(f"multiple linked addresses for {name}")
                functions[name] = addr
                needed.remove(stub)
            if needed or len(set(functions.values())) != len(functions):
                raise ValueError(
                    "the module imports do not have distinct linked addresses"
                )
            return tuple(Function(name, addr) for name, addr in functions.items())
        except (OSError, ValueError, subprocess.SubprocessError) as err:
            return f"cannot read native scripted function bases: {err}"


def initializer_records(globals_, items):
    for i, attrs in enumerate(globals_.values()):
        offset = 0
        for attr in attrs:
            tokens = koantext.tokens(attr)
            kind = tokens[0].text
            if kind == "zeros":
                offset += int(tokens[2].text)
            elif kind == "units":
                offset += sum(t.kind == "int" for t in tokens)
            elif kind == "addr":
                target = link_name(tokens[2].text)
                target_kind, ordinal = items[target]
                addend = int(tokens[4].text) if len(tokens) > 4 else 0
                yield (3, i, offset, target_kind, ordinal, addend)
                offset += 8


def write(path: Path, text: str, image):
    reader = koantext.Reader(text)
    funcs = [f for f in reader.module() if not f.scope]
    linked = image.functions
    if isinstance(linked, str):
        raise OSError(linked)
    actual = {f.name: f.address for f in linked}
    definitions = {link_name(f.symbol) for f in funcs}
    declarations = [d for name, d in reader.declarations.items() if name == d.symbol]
    imports = {link_name(d.symbol) for d in declarations}
    if not definitions <= actual.keys() or actual.keys() - definitions - imports:
        raise ValueError("the module functions and the linked symbols disagree")
    public = image.linked(
        lambda binding, kind, section: (
            (binding, kind, section) == ("T", "FUNC", ".text")
        ),
        "exported function",
    )
    if public.keys() != {link_name(f.symbol) for f in funcs if f.exported}:
        raise ValueError(
            "the module and linked executable disagree on exported functions"
        )
    # Each record consists of six native little-endian 64-bit words. A global's
    # index refers to the table already linked for the normal memory report.
    records = []
    for f in funcs:
        symbol = link_name(f.symbol)
        records.append((0, actual[symbol], 0, 0, 1, int(symbol in public)))
    for i, attrs in enumerate(reader.globals.values()):
        nums = {}
        for attr in attrs:
            if m := re.fullmatch(r"(memory|size|align)\(([0-9]+)\)", attr):
                nums[m[1]] = int(m[2])
        records.append(
            (
                1,
                i,
                nums.get("memory", 0),
                nums["size"],
                nums["align"],
                int("const" in attrs),
            )
        )
    items = {link_name(f.symbol): (0, i) for i, f in enumerate(funcs)}
    items.update({link_name(symbol): (1, i) for i, symbol in enumerate(reader.globals)})
    for i, d in enumerate(declarations):
        symbol = link_name(d.symbol)
        if symbol in actual:
            records.append((2, i, actual[symbol], 0, 0, 0))
            items[symbol] = (2, i)
    records.extend(initializer_records(reader.globals, items))
    path.write_bytes(b"".join(struct.pack("<6Q", *record) for record in records))
