"""The random number generator of the generators and the tests: SplitMix64,
as funk's `generate::Rng` has it, so that a seed gives the same numbers.
"""


struct Rng(Copyable, Movable):
    """A SplitMix64 generator."""

    var state: UInt64
    """The generator's state."""

    def __init__(out self, seed: UInt64):
        """A generator from a seed."""
        self.state = seed

    def next_u64(mut self) -> UInt64:
        """The next 64 random bits."""
        self.state = self.state + 0x9E3779B97F4A7C15
        var z = self.state
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9
        z = (z ^ (z >> 27)) * 0x94D049BB133111EB
        return z ^ (z >> 31)

    def below(mut self, n: UInt64) -> UInt64:
        """A number below `n`, which must not be 0."""
        return self.next_u64() % n

    def one_in(mut self, n: UInt64) -> Bool:
        """True once in `n` times."""
        return self.below(n) == 0
