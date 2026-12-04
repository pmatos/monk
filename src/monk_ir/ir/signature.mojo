"""Function types and the per-parameter and per-result attribute lists
shared by definitions and external declarations."""

from monk_ir.ir.attr import Attr, Type


@fieldwise_init
struct FuncType(Copyable, Equatable, Movable):
    """The type of a function: what it takes and what it returns."""

    var params: List[Type]
    """The parameter types."""
    var results: List[Type]
    """The result types."""


def trim_attrs(var attrs: List[List[Attr]]) -> List[List[Attr]]:
    """The lists of attributes `attrs`, with the empty lists at the end left
    out: the form a `Func` holds them in (`trimAttrs`)."""
    while len(attrs) > 0 and len(attrs[len(attrs) - 1]) == 0:
        _ = attrs.pop()
    return attrs^


def attrs_trimmed(attrs: List[List[Attr]], n: Int) -> Bool:
    """Whether the lists of attributes `attrs` of `n` places are in the form
    a `Func` holds them in (`AttrsTrimmed`): at most one list per place, and
    no empty list at the end."""
    return len(attrs) <= n and (
        len(attrs) == 0 or len(attrs[len(attrs) - 1]) > 0
    )


def push_attrs(mut lists: List[List[Attr]], index: Int, var attrs: List[Attr]):
    """Sets `attrs` as the attributes of the place at `index`, the one after
    the last place so far, keeping the list in its short form."""
    while len(lists) < index:
        lists.append(List[Attr]())
    lists.append(attrs^)
    lists = trim_attrs(lists^)


def attrs_of(lists: List[List[Attr]], i: Int) -> List[Attr]:
    """The attributes of the place at `i`: none past those held."""
    if i < len(lists):
        return lists[i].copy()
    return List[Attr]()
