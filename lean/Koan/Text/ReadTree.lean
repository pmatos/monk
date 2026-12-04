import Koan.Text.Lex

/-! The grammar reads a tree of strings, attributes, and source positions before
resolving dialect operations or operand types. -/

namespace Koan.Text

/-- A definition as written, `%x: T`: the value's name and position, and
its type as written, with the type's position. -/
structure SDef where
  name : Name
  pos : TextPos
  ty : Attr
  tyPos : TextPos

mutual
/-- An op as written, before it is decoded. -/
structure SOp where
  results : List SDef
  name : String
  namePos : TextPos
  attrs : List Attr
  operands : List (Name × TextPos)
  succs : List Succ
  regions : List SRegion
  loc : LocRef

/-- A block as written. -/
structure SBlock where
  label : Name
  params : List SDef
  ops : List SOp

/-- A region as written: the kind it names, if any, and its blocks. -/
structure SRegion where
  kind : Option Name
  blocks : List SBlock
end

mutual
/-- An item as written: `kind @sym(params) -> results attrs { body }`. Each
parameter may carry attributes after its type, `paramAttrs` holding one
list for each, and the parameters may end in `...`, at `variadic`. A
result may carry attributes after its type too: `resultAttrs` holds those
of each result that a comma follows, and the attributes after the last
result are the item's, `attrs`. -/
structure SItem where
  kind : String
  kindPos : TextPos
  name : String
  params : List SDef
  paramAttrs : List (List (Attr × TextPos))
  variadic : Option TextPos
  results : List (Attr × TextPos)
  resultAttrs : List (List (Attr × TextPos))
  attrs : List (Attr × TextPos)
  body : SBody
  /-- The optional word between the kind and the symbol. -/
  modifier : Option String := none

/-- The body of an item: blocks, or a dialect set and items. An empty body
is no blocks. -/
inductive SBody where
  | blocks (bs : List SBlock)
  | items (dialects : List Name) (is : List SItem) (target : Option String := none)
end

/-- A module as written: its dialect set, the entries of its data layout,
each with its position, its items, then its location table. -/
structure SModule where
  dialects : List Name
  layout : List (Attr × TextPos)
  items : List SItem
  locs : LocTable
  target : optParam (Option String) none := none

end Koan.Text
