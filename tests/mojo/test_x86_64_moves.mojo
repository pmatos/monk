"""The tests of funk's `lower/moves.rs`."""

from std.testing import TestSuite, assert_equal, assert_true

from monk_x86_64.lower.moves import Src, Step, sequence


def run(steps: List[Step[Int]], n: Int) raises -> List[Int]:
    """Runs `steps` on slots `0..n` that hold their own numbers, with a
    scratch register that holds nothing yet."""
    var slots = List[Int]()
    for i in range(n):
        slots.append(i)
    var temp: Optional[Int] = None
    for step in steps:
        match step:
            case .save(d):
                temp = slots[d]
            case .copy(c):
                match c[0]:
                    case .at(s):
                        slots[c[1]] = slots[s]
                    case .temp():
                        if not temp:
                            raise Error("the register was saved")
                        slots[c[1]] = temp.value()
    return slots^


def at_once(moves: List[Tuple[Int, Int]], n: Int) -> List[Int]:
    """The slots after `moves` done at once."""
    var slots = List[Int]()
    for i in range(n):
        slots.append(i)
    for m in moves:
        slots[m[0]] = m[1]
    return slots^


def cycles(moves: List[Tuple[Int, Int]], n: Int) -> Int:
    """The number of cycles among `moves`: chains of copies, each reading
    the slot that the next one writes, that come back to where they
    started. Found by walking from each slot to the slot it reads."""
    var reads = List[Optional[Int]](length=n, fill=None)
    for m in moves:
        if m[0] != m[1]:
            reads[m[0]] = m[1]
    # 0: not walked yet, 1: on the current walk, 2: walked before.
    var state = List[Int](length=n, fill=0)
    var count = 0
    for start in range(n):
        var at: Optional[Int] = start
        var walk = List[Int]()
        while at:
            var v = at.value()
            if state[v] != 0:
                if state[v] == 1:
                    count += 1
                break
            state[v] = 1
            walk.append(v)
            at = reads[v]
        for v in walk:
            state[v] = 2
    return count


def saves(steps: List[Step[Int]]) -> Int:
    """The number of saves among `steps`."""
    var count = 0
    for s in steps:
        match s:
            case .save(_):
                count += 1
            case _:
                pass
    return count


def shown(steps: List[Step[Int]]) -> String:
    """The steps, for a test's message."""
    var out = String()
    for s in steps:
        out += String(s, " ")
    return out^


def test_only_a_cycle_goes_through_the_register() raises:
    var swap = sequence[Int]([(0, 1), (1, 0)])
    var want_swap: List[Step[Int]] = [
        Step[Int].save(0),
        Step[Int].copy((Src[Int].at(1), 0)),
        Step[Int].copy((Src[Int].temp(), 1)),
    ]
    assert_true(swap == want_swap, shown(swap))
    var rotate = sequence[Int]([(0, 1), (1, 2), (2, 0)])
    assert_equal(len(rotate), 4)
    assert_true(run(rotate, 3) == [1, 2, 0])
    assert_equal(len(sequence[Int]([(0, 0), (1, 1)])), 0)
    var fan = sequence[Int]([(1, 0), (2, 0)])
    var want_fan: List[Step[Int]] = [
        Step[Int].copy((Src[Int].at(0), 1)),
        Step[Int].copy((Src[Int].at(0), 2)),
    ]
    assert_true(fan == want_fan, shown(fan))
    # Slot 0 feeds 1 and 2, and 2 feeds 0: the copy into 1 goes first,
    # then the swap of 0 and 2 goes through the register.
    var both = sequence[Int]([(1, 0), (2, 0), (0, 2)])
    var want_both: List[Step[Int]] = [
        Step[Int].copy((Src[Int].at(0), 1)),
        Step[Int].save(2),
        Step[Int].copy((Src[Int].at(0), 2)),
        Step[Int].copy((Src[Int].temp(), 0)),
    ]
    assert_true(both == want_both, shown(both))
    assert_true(run(both, 3) == [2, 0, 0])
    # Two swaps need two saves, and a chain needs none.
    var swaps: List[Tuple[Int, Int]] = [(0, 1), (1, 0), (2, 3), (3, 2)]
    assert_equal(cycles(swaps, 4), 2)
    assert_equal(saves(sequence(swaps)), 2)
    assert_equal(cycles([(0, 1), (1, 2)], 3), 0)
    assert_equal(cycles([(1, 0), (2, 0), (0, 2)], 3), 1)


struct XorShift(Movable):
    """The test's generator of numbers."""

    var seed: UInt64
    """The generator's state."""

    def __init__(out self, seed: UInt64):
        """A generator from `seed`."""
        self.seed = seed

    def next(mut self, m: UInt64) -> UInt64:
        """The next number below `m`."""
        self.seed ^= self.seed << 13
        self.seed ^= self.seed >> 7
        self.seed ^= self.seed << 17
        return self.seed % m


def test_every_parallel_move_is_done_in_sequence() raises:
    var rng = XorShift(0x2545_F491_4F6C_DD1D)
    for _ in range(20_000):
        var n = 1 + Int(rng.next(7))
        var dsts = List[Int]()
        for i in range(n):
            dsts.append(i)
        for i in range(n - 1, 0, -1):
            var j = Int(rng.next(UInt64(i + 1)))
            var t = dsts[i]
            dsts[i] = dsts[j]
            dsts[j] = t
        var keep = Int(rng.next(UInt64(n + 1)))
        while len(dsts) > keep:
            _ = dsts.pop()
        var moves = List[Tuple[Int, Int]]()
        for d in dsts:
            moves.append((d, Int(rng.next(UInt64(n)))))
        var steps = sequence(moves)
        assert_true(run(steps, n) == at_once(moves, n), shown(steps))
        var copies = 0
        for m in moves:
            if m[0] != m[1]:
                copies += 1
        var s = saves(steps)
        assert_equal(s, cycles(moves, n), shown(steps))
        assert_equal(len(steps), copies + s, shown(steps))


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
