from std.memory import ArcPointer

__enum Attr:
    case int(Int)
    case text(String)
    case list(List[ArcPointer[Attr]])

def show(a: Attr) -> String:
    match a:
        case .int(v):
            return String(v)
        case .text(s):
            return s
        case .list(xs):
            var out = String("[")
            for ref x in xs:
                out += show(x[]) + ","
            return out + "]"

def main() raises:
    var inner: List[ArcPointer[Attr]] = [ArcPointer(Attr.int(1)), ArcPointer(Attr.text("a"))]
    print(show(Attr.list(inner^)))
