def f(x: Int) -> String:
    match x:
        case 1:
            return "one"
        case _:
            return "other"


def g(o: Optional[Int]) -> Int:
    if case .Some(v) = o:
        return v
    return -1


def main() raises:
    print(f(1), g(Optional[Int](5)))
