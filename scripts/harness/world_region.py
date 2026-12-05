"""The native state of a single escaped allocation at an observation boundary."""

from dataclasses import dataclass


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

    @property
    def name(self):
        return f"{self.kind} at 0x{self.address:x}"
