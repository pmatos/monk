"""Symbols owned by the module object and their fixed addresses after linking."""

import os
import re
import subprocess
from dataclasses import dataclass, replace
from functools import cached_property
from pathlib import Path

from native_ends import Function

# The symbol spelling of monk_x86_64.abi.symbol. Private runtime symbols
# and executable-only entry aliases are outside this namespace.
KOAN_SYMBOL = re.compile(r"(?:[a-zA-Z][a-zA-Z0-9._]*|__funk_sym_(?:[a-f0-9]{2})*)")
WORD = re.compile(r"[a-zA-Z_][a-zA-Z0-9._]*")
ESCAPE = re.compile(r'\\(?:u\{([0-9a-f]{1,6})\}|(["\\nt]))')


def link_name(printed: str) -> str:
    """Map a name in the native memory report to its ELF symbol."""
    if not printed.startswith("@"):
        raise ValueError(f"invalid reported global name {printed!r}")
    name = printed[1:]
    if not WORD.fullmatch(name):
        if len(name) < 2 or name[0] != '"' or name[-1] != '"':
            raise ValueError(f"invalid reported global name {printed!r}")

        def decode(match):
            scalar, short = match.groups()
            return (
                chr(int(scalar, 16))
                if scalar
                else {"n": "\n", "t": "\t"}.get(short, short)
            )

        name = ESCAPE.sub(decode, name[1:-1])
    return linked_name(name)


def linked_name(name: str) -> str:
    """The ELF spelling for a decoded Koan symbol."""
    if WORD.fullmatch(name) and not name.startswith("_"):
        return name
    return "__funk_sym_" + name.encode().hex()


def symbols(path: Path, include=KOAN_SYMBOL.fullmatch):
    output = subprocess.check_output(
        ["nm", "--format=sysv", "--radix=x", "--", str(path)],
        env={**os.environ, "LC_ALL": "C"},
        stderr=subprocess.STDOUT,
        text=True,
        errors="backslashreplace",
        # The harness's tool limit (tools.TIMEOUT): CI runners are loaded.
        timeout=120,
    )
    rows = []
    for line in output.splitlines():
        fields = [field.strip() for field in line.split("|")]
        if len(fields) == 7:
            name, value, binding, kind, _, _, section = fields
            if include(name):
                rows.append(
                    (name, int(value, 16) if value else 0, binding, kind, section)
                )
    return rows


@dataclass
class Executable:
    """One successful build. Every test of the module shares its symbol lookup."""

    path: Path

    @cached_property
    def module_symbols(self):
        return symbols(Path(str(self.path) + ".o"))

    @cached_property
    def linked_symbols(self):
        with self.path.open("rb") as file:
            header = file.read(20)
        if header[:6] != b"\x7fELF\x02\x01" or header[16:20] != b"\x02\x00\x3e\x00":
            raise ValueError(f"{self.path} is not a fixed-address x86-64 ELF")
        return symbols(self.path)

    def linked(self, select, kind):
        """Actual linked addresses for symbols selected from the module object."""
        names = {name for name, _, *fields in self.module_symbols if select(*fields)}
        found = {}
        if names:
            for name, address, *fields in self.linked_symbols:
                if name in names and select(*fields):
                    if name in found:
                        raise ValueError(
                            f"{self.path} has multiple {kind} definitions for {name}"
                        )
                    found[name] = address
            for name in sorted(names - found.keys()):
                raise ValueError(f"{self.path} has no definition for {name}")
        return found

    @cached_property
    def functions(self) -> tuple[Function, ...] | str:
        """Every module function at its linked base, or why it cannot be observed."""
        try:
            linked = self.linked(
                lambda b, k, s: b in ("t", "T") and k == "FUNC" and s == ".text",
                "function",
            )
            if not linked:
                raise ValueError("the module object defines no koan function")
            if len(set(linked.values())) != len(linked):
                raise ValueError(f"{self.path} shares a base between module functions")
            return tuple(Function(name, address) for name, address in linked.items())
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            return f"cannot read native function bases: {error}"

    @cached_property
    def exported(self):
        """Public Koan data definitions, independent of the reference's exports."""
        try:
            return self.linked(
                lambda b, k, s: k == "OBJECT" and b in ("B", "D", "R"), "object"
            )
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            return f"cannot read native exported globals: {error}"

    def globals(self, report):
        """Join public ELF symbols to the live allocations printed by the executable."""
        exported = self.exported
        if isinstance(exported, str):
            return exported
        if not exported:
            return report
        seen = set()
        globals_ = []
        for g in report:
            try:
                symbol = link_name(g.name)
            except ValueError as error:
                return str(error)
            if symbol in exported:
                if symbol in seen or exported[symbol] != g.address:
                    return (
                        f"native memory report disagrees with exported symbol {g.name}"
                    )
                seen.add(symbol)
                g = replace(g, exported=True)
            globals_.append(g)
        for missing in sorted(exported.keys() - seen):
            return f"native memory report omits exported symbol {missing}"
        return tuple(globals_)
