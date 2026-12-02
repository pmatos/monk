"""Random texts for the parsers: tokens of koan in any order, and random
bytes. The port of funk's `generate/soup.rs`. The property tests parse
them, and `koan-ref fmt` reads them through the `koan_programs` example
(pmatos/funk#165).
"""

from monk_ir.generate.draw import pick
from monk_ir.generate.rng import Rng


def tokens() -> List[String]:
    """The tokens of a soup."""
    return [
        "func",
        "@f",
        '@"x y"',
        "@1",
        "@4294967296",
        "(",
        ")",
        "{",
        "}",
        "%a",
        "%b",
        ": i32",
        ": i1",
        "=",
        "const",
        "add",
        "sub",
        "mul",
        "nuw",
        "nsw",
        "freeze",
        "poison",
        "and",
        "or",
        "xor",
        "shl",
        "lshr",
        "ashr",
        "zext",
        "sext",
        "trunc",
        ": i64",
        "sdiv",
        "udiv",
        "srem",
        "urem",
        "exact",
        "icmp",
        "slt",
        "uge",
        "select",
        "icmp.slt",
        "ret",
        "br",
        "cond_br",
        "unreachable",
        "^loop(",
        "^loop",
        "true",
        "-1",
        "1",
        "^entry",
        ":",
        ",",
        "->",
        "...",
        "sext",
        "zext",
        "locs",
        "unknown",
        '"s"',
        "fused(",
        "// c\n",
        "\n",
    ]


def token_soup(mut rng: Rng) -> String:
    """Up to 39 tokens of koan, in any order."""
    var all = tokens()
    var n = Int(rng.below(40))
    var text = List[String]()
    for _ in range(n):
        text.append(all[pick(rng, len(all))])
    return String(" ").join(text)


def random_bytes(mut rng: Rng) -> List[Byte]:
    """Up to 63 random bytes."""
    var out = List[Byte]()
    for _ in range(Int(rng.below(64))):
        out.append(Byte(rng.next_u64()))
    return out^
