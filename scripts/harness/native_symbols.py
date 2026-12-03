"""Linked bases of koan functions in the fixed-address x86-64 executable."""

import os
import re
import subprocess
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path

from native_ends import Function

# The symbol spelling of monk_x86_64.abi.symbol. Private runtime symbols
# and executable-only entry aliases are outside this namespace.
KOAN_SYMBOL = re.compile(r"(?:[a-zA-Z][a-zA-Z0-9._]*|__funk_sym_(?:[a-f0-9]{2})*)")


def text_functions(path: Path, names=None) -> dict[str, int]:
    """Typed .text definitions, including locals. When reading the linked
    executable, consider only names defined in the module object."""
    output = subprocess.check_output(
        ["nm", "--defined-only", "--format=sysv", "--radix=x", "--", str(path)],
        env={**os.environ, "LC_ALL": "C"},
        stderr=subprocess.STDOUT,
        text=True,
        errors="backslashreplace",
        # The harness's tool limit (tools.TIMEOUT): CI runners are loaded.
        timeout=120,
    )
    found = {}
    for line in output.splitlines():
        fields = [field.strip() for field in line.split("|")]
        if len(fields) != 7:
            continue
        name, value, binding, kind, _, _, section = fields
        if binding not in ("t", "T") or kind != "FUNC" or section != ".text":
            continue
        if not KOAN_SYMBOL.fullmatch(name) or (names is not None and name not in names):
            continue
        if name in found:
            raise ValueError(f"{path} has multiple function definitions for {name}")
        found[name] = int(value, 16)
    return found


@dataclass
class Executable:
    """One successful build. Every test of the module shares its symbol lookup."""

    path: Path

    @cached_property
    def functions(self) -> tuple[Function, ...] | str:
        """Every module function at its linked base, or why it cannot be observed."""
        try:
            with self.path.open("rb") as file:
                header = file.read(20)
            # ELF64, little endian, ET_EXEC, EM_X86_64. A PIE's linked value
            # alone would not give its address in the observed process.
            if header[:6] != b"\x7fELF\x02\x01" or header[16:20] != b"\x02\x00\x3e\x00":
                raise ValueError(f"{self.path} is not a fixed-address x86-64 ELF")
            module = text_functions(Path(str(self.path) + ".o"))
            if not module:
                raise ValueError("the module object defines no koan function")
            linked = text_functions(self.path, module)
            for name in module:
                if name not in linked:
                    raise ValueError(f"{self.path} has no definition for {name}")
            if len(set(linked.values())) != len(linked):
                raise ValueError(f"{self.path} shares a base between module functions")
            return tuple(Function(name, address) for name, address in linked.items())
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            return f"cannot read native function bases: {error}"
