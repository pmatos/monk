import VersoManual
import Koan.Text.Decode
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on decoding, which renders
`Koan.Text.Decode` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Decoding: readable blocks" =>

:::moduleDocs (fingerprint := "1638853339191644832")
:::

:::readable Koan.Text.Scope Koan.Text.decodeType Koan.Text.decodeDef Koan.Text.define (pin := Koan.DialectText) (fingerprint := "16024239719100958288")
*Definition: the scope, and adding definitions to it.* The _scope_ of a
function is a table that gives each value the function defines its type.
A type written at the position $`p` is decoded with the dialect's
$`\mathrm{decodety}`, from the
{ref "The-koan-specification--Text-format--Grammar"}[grammar section]; when
it is undefined, the type is an error at $`p`, "does not decode". A
definition decodes to its value's name and its decoded type. Definitions
are added to the scope one by one, in order, and a value that is already
in the scope is an error at its second definition, "is defined twice".
:::

:::readable Koan.Text.defineBlocks Koan.Text.defineOps Koan.Text.defineRegions (fingerprint := "16794694908691905414")
*Definition: the first pass.* The first pass adds every definition of some
blocks to the scope, at any depth, in the order of the text: for each
block, its arguments, then, for each of its ops, the op's results and then
the definitions of the blocks of its regions.
:::

:::readable Koan.Text.operandTypes (fingerprint := "356163641418728019")
*Definition: the types of an op's operands.* The type of each operand is
the type that the scope gives its value. An operand whose value the
function $`f` does not define is an error at the operand, "value `%x` is
not defined in" $`f`.
:::

:::readable Koan.Text.decodeBlocks Koan.Text.decodeOps Koan.Text.decodeRegions (pin := Koan.DialectText) (fingerprint := "6235042069596119778")
*Definition: the second pass.* The second pass decodes the blocks of a
function, in its scope. A block keeps its label, and decodes its arguments
and then its ops. Each op is decoded in this order:

* the types of its operands, from the scope;
* its results, each with its decoded type;
* its op instance, $`\mathrm{decodeop}(n, a^*, t^*, r^*)`, from its name
  $`n`, its attributes $`a^*`, the types $`t^*` of its operands and the
  types $`r^*` of its results; when it is undefined, the op is an error at
  its name, "does not decode";
* its regions, in turn: each keeps the kind it names, if any, and decodes
  its blocks.

The op keeps its results, its operands by name, its successors as written
and its location reference.
:::

:::readable Koan.Text.decodeFunc (fingerprint := "12583501826680912042")
*Definition: decoding a function.* A function is decoded from its symbol,
its parameters, its result types and its blocks: first its result types,
then the scope, built by the first pass from its parameters and then its
blocks, then its parameters, and then its blocks by the second pass, in
that scope. So its errors are found in that order. Its body is a region of
the core's kind. Decoding the surrounding `func` item supplies the signature
attributes, the variadic flag and the linkage. Before that step the function
has empty attribute lists, a fixed parameter list and internal linkage.
:::

:::readable Koan.Text.funcResultAttrs Koan.Text.funcBlocks Koan.Text.externResultAttrs Koan.Text.externResultAttrs_eq_ok Koan.Text.plainHeader (pin := Koan.trimAttrs) (fingerprint := "17710482844650563228")
*Definitions: the parts of an item's header.*

* The attributes of a `func`'s results are those after each result's type,
  the item's attributes being those of its last result, with the empty
  lists at the end left out. A `func` with no results and attributes is an
  error at its first attribute, "a func with no results has no
  attributes".
* The blocks of a `func`'s body are its blocks, or none when it is empty; a
  body that holds a dialect set is an error at the kind, "a func's body
  holds blocks, not a dialect set", and one that holds items an error at
  the kind of the first of them.
* The attributes of an `extern`'s results are read as a `func`'s, and one
  with no results and attributes is an error at its first attribute, "an
  extern with no results has no attributes". So they decode exactly when a
  `func`'s do, to the same lists.
* An item other than a `func` or an `extern` has a plain header: no parameter carries
  attributes, the parameters do not end in `...`, and no result that a
  comma follows carries attributes. Otherwise it is an error at the first
  such attribute, or at the `...`.
:::

:::readable Koan.Text.decodeFuncItem Koan.Text.decodeExternItem Koan.Text.moduleHeader Koan.Text.decodeDialectItem Koan.Text.decodeItem Koan.Text.decodeGlobal Koan.Text.decodeItems Koan.Text.decodeItems_eq_mapM Koan.Text.decodeMemLayout Koan.Text.decodeModule (fingerprint := "12325169392318292536")
*Definition: decoding an item and a module.* An item decodes as a function,
as an external declaration (ADR-2026-11-09-1547), as a nested module
(ADR-2026-11-10-1510), as an aggregate's layout (ADR-2026-11-16-1546), as a
global (ADR-2026-11-09-1546) or as an item of a dialect's kind
(ADR-2026-11-09-1543):

* a `func` decodes the attributes of its results, then the blocks of its
  body, then the function, each as above, and stops at the first error; the
  function keeps the linkage read before its symbol and the attributes of
  its parameters and results, without
  their positions and without the empty lists at the end, and whether its
  parameters end in `...`;
* an `extern` whose body is not empty is an error at its kind, "an extern
  has an empty body"; otherwise it decodes the attributes of its results,
  then its signature as a function's with no blocks, its result types and
  then its parameters, each named once, and keeps, as a `func` does, the
  attributes of its parameters and results and whether its parameters end
  in `...`. The declaration also retains its `nocallback` promise exactly
  when the header carries that modifier;
* an item of any other kind first checks that its header is plain;
* a `module` with parameters, results or attributes is an error at the
  first of them;
* a `module` whose body holds blocks is an error at its kind, and one whose
  body is empty decodes as a module with no dialect set and no items;
* any other `module` decodes its items, in order, and keeps its dialect
  set and its optional target;
* an `aggregate` decodes as its layout, as above;
* a `global` item with parameters or results is an error at the first of
  them, and one whose body is not empty an error at its kind; otherwise it
  decodes as the global its attributes read, as the section on globals
  says, or is an error at the attribute that does not read, or at its kind
  when there are too few;
* an item whose kind is a word of a dialect, a word with a `.`, is an
  error at its kind, "an item of a dialect's kind has an empty body", when
  its body is not empty; otherwise it decodes its result types and its
  parameters, and keeps its kind, its symbol and its attributes as they
  were read, whichever dialects the reader holds;
* an item of any other kind is an error at its kind, "unknown item kind".

A list of items decodes each item in order, and stops at the first error.
A module decodes each entry of its data layout, in order, then its items,
and keeps its dialect set, its location table and its optional target as
they were read. An
entry that
{ref "The-koan-specification--Text-format--Grammar"}[does not decode] is an
error at its position, "not an entry of the data layout". Decoding rejects no dialect set: whether a set
names known dialects, and whether the module's words keep to it, is a rule
of validation, and so is whether a dialect registers the kind of an item.
:::

:::readable Koan.Text.decodeField Koan.Text.decodeAggregate (pin := Koan.Field.decode) (pin := Koan.Aggregate.decodeNumber) (fingerprint := "16507233222723918972")
*Definitions: decoding an aggregate's layout.* A field decodes as
$`\mathrm{decode}` of its attribute says, or is an error at the attribute.
An item of kind `aggregate` decodes when it has no parameters, no results,
an empty body and at least three attributes: `memory(n)`, `size(z)` and
`align(a)`, then its fields, each decoded in turn
(ADR-2026-11-16-1546). It is an error at its first parameter or result, at
its kind when its body is not empty or it has fewer than three attributes,
at the first of the three that does not decode, and at the first field that
does not.
:::

:::readable Koan.parse (pin := Koan.Text.lex) (pin := Koan.Text.readModule) (fingerprint := "16854937684024547379")
*Definition: the parser.* The parser of a dialect with a
{ref "The-koan-specification--Text-format--Grammar"}[text] reads a text in
three steps, and stops at the first error, with its position: it
{ref "The-koan-specification--Text-format--The-parser"}[lexes] the text into
tokens, reads them by the grammar into a module as written, and decodes
that module. It gives the decoded module, or the error.
:::
