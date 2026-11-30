# Sum types (#1): a __union holds one payload per case, and a match that
# misses a case is an error under --Werror. A union cannot hold itself, even
# through ArcPointer, so a tree of attributes lives in an arena: a list of
# nodes that refer to each other by index.
from std.testing import assert_equal, TestSuite


__union Attr:
    case int(Int)
    case text(String)
    case list(List[Int])


def show(arena: List[Attr], at: Int) -> String:
    match arena[at]:
        case .int(v):
            return String(v)
        case .text(s):
            return s
        case .list(ids):
            var out = String("[")
            for i in ids:
                out += show(arena, i) + ","
            return out + "]"


def test_arena() raises:
    var arena: List[Attr] = [Attr.int(1), Attr.text("a")]
    arena.append(Attr.list([0, 1]))
    assert_equal(show(arena, 2), "[1,a,]")


def main() raises:
    TestSuite.discover_tests[__functions_in_module()]().run()
