import VersoManual
import Koan.Validation.Global
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a global's rules, which renders
`Koan.Validation.Global` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "A global's rules: readable blocks" =>

:::moduleDocs (fingerprint := "15940417313869297757")
:::

:::readable Koan.Global.named? Koan.Global.targetMem? Koan.InitPiece.unitCount Koan.Global.initUnits (fingerprint := "2449499553080783073")
*Definition: the units of an initializer.* Among the globals $`gs` of a
table, $`\mathrm{named?}(gs, s)` is the first with the symbol $`s`. In the
memory $`n` of a module whose data layout is $`\ell`, a piece
$`\mathsf{units}~u^*` takes one unit for each $`u`, $`\mathsf{zeros}~k`
takes $`k`, and $`\mathsf{addr}~s~k` takes the units of one pointer of the
target's memory, as a pointer stored in $`n` does (ADR-2026-11-12-2125).
A global's address belongs to its declared memory, and the address of a
defined function or an external declaration belongs to memory 0. An
unresolved address takes zero units and fails validation.
The units of a global's initializer are those of its pieces, summed.
:::

:::readable Koan.InitPiece.Fits Koan.Global.Valid Koan.Module.GlobalsValid (fingerprint := "10944947872198977579")
*Definition: a valid global.* A global $`G` of the memory $`n` is valid as
an item of a table whose globals are $`gs`, in a module whose data layout
is $`\ell`, when:

* its numbers are within the limit;
* $`\ell` declares $`n`;
* its alignment is a power of two no larger than $`2^{24} - 1`;
* each unit $`u` of its initializer is below $`2^U`, where $`U` is the
  unit width of $`n`, and each address names a global, a defined
  function or an external declaration of the same symbol table
  (ADR-2026-11-10-1510; the human ruled declarations in on 2026-12-05,
  #182);
* its initializer takes no more units than its size.

The units past the initializer are a run's question, not validation's. A
module's globals are valid when each global of each of its symbol tables
is valid as an item of that table.
:::
