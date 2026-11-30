# A match that misses a case of a __union: check-mojo-probes.sh expects
# --Werror to reject this file.
__union Op:
    case const(Int)
    case add(Int)
    case nop()


def eval(op: Op) -> Int:
    match op:
        case .const(v):
            return v
        case .nop():
            return 0
    return -1


def main() raises:
    print(eval(Op.nop()))
