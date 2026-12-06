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


def dynamic_imports(path: Path) -> dict[str, int]:
    """Each function that the executable imports from a shared library and
    whose address it takes, at the canonical PLT entry that `ld` gave it: the
    nonzero value of its undefined dynamic symbol. Every reference to the
    function, a GOT load included, resolves to that entry. A function that is
    only called keeps the value 0 and has no address here."""
    output = subprocess.check_output(
        ["readelf", "-W", "--dyn-syms", "--", str(path)],
        env={**os.environ, "LC_ALL": "C"},
        stderr=subprocess.STDOUT,
        text=True,
        errors="backslashreplace",
        timeout=120,
    )
    found = {}
    for line in output.splitlines():
        fields = line.split()
        if len(fields) < 8 or not fields[0].endswith(":"):
            continue
        _, value, _, kind, _, _, section, name = fields[:8]
        if kind != "FUNC" or section != "UND" or not int(value, 16):
            continue
        name = name.split("@")[0]
        if found.get(name, int(value, 16)) != int(value, 16):
            raise ValueError(f"{path} has multiple PLT entries for {name}")
        found[name] = int(value, 16)
    return found


@dataclass
class Executable:
    """One successful build. Every test of the module shares its symbol lookup."""

    path: Path

    @cached_property
    def module_symbols(self):
        """The module object's symbols that are words: its koan symbols and
        the C symbols of its external declarations."""
        return symbols(Path(str(self.path) + ".o"), WORD.fullmatch)

    @cached_property
    def linked_symbols(self):
        with self.path.open("rb") as file:
            header = file.read(20)
        if header[:6] != b"\x7fELF\x02\x01" or header[16:20] != b"\x02\x00\x3e\x00":
            raise ValueError(f"{self.path} is not a fixed-address x86-64 ELF")
        return symbols(self.path)

    def linked(self, select, kind):
        """Actual linked addresses for symbols selected from the module object."""
        names = {
            name
            for name, _, *fields in self.module_symbols
            if KOAN_SYMBOL.fullmatch(name) and select(*fields)
        }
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

    def declarations(self) -> dict[str, int]:
        """The external declarations whose address the module takes, at
        their linked addresses: the module object's undefined C symbols
        that the executable imports (`dynamic_imports`). The entry object of
        `monk build` holds an absolute `.quad` of each of them, which gives
        each one a canonical PLT entry
        (docs/decisions/x86-64-backend-abi.md#indirect-calls-to-external-declarations).
        A C symbol that the executable defines itself is at that definition.
        The private `__funk` and `__monk` symbols, the runtime's and the
        scripted build's stubs, and the linker's `_GLOBAL_OFFSET_TABLE_` are
        not declarations' C symbols."""
        undefined = {
            name
            for name, _, binding, _, section in self.module_symbols
            if binding == "U"
            and section == "*UND*"
            and not name.startswith(("__funk", "__monk"))
            and name != "_GLOBAL_OFFSET_TABLE_"
        }
        if not undefined:
            return {}
        found = {
            name: address
            for name, address in dynamic_imports(self.path).items()
            if name in undefined
        }
        missing = undefined - found.keys()
        if missing:
            defined = {}
            for name, address, _, _, section in symbols(self.path, WORD.fullmatch):
                if name not in missing or section == "*UND*":
                    continue
                if defined.setdefault(name, address) != address:
                    raise ValueError(f"{self.path} defines {name} twice")
            found.update(defined)
        return found

    @cached_property
    def functions(self) -> tuple[Function, ...] | str:
        """Every module function and every external declaration whose
        address the module takes, at its linked base, or why they cannot be
        observed."""
        try:
            linked = self.linked(
                lambda b, k, s: b in ("t", "T") and k == "FUNC" and s == ".text",
                "function",
            )
            if not linked:
                raise ValueError("the module object defines no koan function")
            for name, address in self.declarations().items():
                if name in linked:
                    raise ValueError(f"{self.path} defines and imports {name}")
                linked[name] = address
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
