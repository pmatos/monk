import VersoManual
import Koan.Text.GlobalLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on globals in text, proved, which renders
`Koan.Text.GlobalLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Globals in text, proved: readable blocks" =>

:::moduleDocs (fingerprint := "3528309033657078157")
:::

:::readable Koan.InitPiece.units_writable Koan.InitPiece.attr_writable Koan.Global.attr_writable (fingerprint := "13322351550293018720")
*Theorems: a global can be written.* Every attribute that a global
writes can be written as a token, whatever its numbers and symbols: its
heads and flags are words, and its numbers and symbols are tokens.
:::

:::readable Koan.InitPiece.decodeUnits_map Koan.InitPiece.decode_units Koan.InitPiece.decode_zeros Koan.InitPiece.decode_addr_zero Koan.InitPiece.decode_addr_succ Koan.InitPiece.decode_attr (fingerprint := "11471225492754791022")
*Theorem: a piece reads back.* For every piece $`p` whose numbers are
within the limit, reading what $`p` writes gives $`p` back:

$$`\mathrm{decode}(\mathrm{attr}(p)) = p`
:::

:::readable Koan.InitPiece.inLimits_of_decode Koan.InitPiece.mapM_decode_attr Koan.InitPiece.inLimits_of_mapM_decode Koan.Global.decodePieces_map Koan.Global.inLimits_of_decodePieces (fingerprint := "16905403699476614936")
*Theorems: pieces read back, within the limit.* A piece that reads has its
numbers within the limit. The pieces that a global writes read back, from
any index, when their numbers are within the limit, and pieces that read
have their numbers within the limit.
:::

:::readable Koan.Global.decodeFlag_const Koan.Global.decodeFlag_export Koan.InitPiece.map_attr_head Koan.Global.decodeMem_size Koan.Global.decodeMem_memory (fingerprint := "10261394583217127645")
*Theorems: the header reads back.* The flag `const` reads back as
written when what follows starts with no such word, and so does `export`;
what pieces write starts with no word. A global of memory 0 writes no
memory and reads as one, and a global of any other memory within the limit
reads its `memory(n)` back.
:::

:::readable Koan.Global.decodeAttrs_attrs Koan.Global.inLimits_of_decodeAttrs Koan.Global.name_of_decodeAttrs (fingerprint := "14400953819559743682")
*Theorems: a global has one spelling.* For every global $`G` whose numbers
are within the limit, reading the attributes $`G` writes, with its symbol,
gives $`G` back:

$$`\mathrm{decodeAttrs}(\mathrm{sym}(G), \mathrm{attrs}(G)) = G`

And a global that reads from attributes has its numbers within the limit
and the symbol it was read with.
:::
