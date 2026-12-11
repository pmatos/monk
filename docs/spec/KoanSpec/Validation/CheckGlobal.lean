import VersoManual
import Koan.Validation.CheckGlobal
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on checking globals, which renders
`Koan.Validation.CheckGlobal` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "Checking globals: readable blocks" =>

:::moduleDocs (fingerprint := "3286078682091680663")
:::

:::readable Koan.InitPiece.decidableInLimits Koan.Global.decidableInLimits Koan.lt_two_pow_iff_shiftRight Koan.Global.problem (fingerprint := "14159284532289397005")
*Definition: deciding a global's limits.* Whether a piece, and a global,
are within the limit can be decided. A unit $`u` is below $`2^w` exactly
when shifting it right by $`w` leaves 0, so the check of a unit computes
no power of two. A problem about the global $`G` names its symbol.
:::

:::readable Koan.InitPiece.problems Koan.InitPiece.problems_eq_nil Koan.InitPiece.decidableFits (fingerprint := "7545655101905248566")
*Definition: the check of a piece.* The problems of a piece of the
global $`G` are: for $`\mathsf{units}~u^*`, "the unit $`u` of the
initializer does not fit in $`U` bits" for the first $`u` that does not;
for $`\mathsf{addr}~s~k`, "the initializer's address of @$`s` names no
global, defined function or external declaration of its table" when none
exists; and none
for $`\mathsf{zeros}~k`. A piece has no problem exactly when it fits, so
fitting can be decided.
:::

:::readable Koan.Global.problems Koan.Global.problems_eq_nil Koan.Global.decidableValid Koan.SymbolTable.globalProblems Koan.SymbolTable.globalProblems_eq_nil (fingerprint := "7605470513648963452")
*Definition: the check of a global.* The problems of a global $`G` are, in
order: one when a number of $`G` is above $`2^{64} - 1`; "the global lives
in memory $`n`, which the data layout does not declare"; "the global is
aligned to $`a` units: an alignment is a power of two no larger than
16777215"; the problems of each piece, in order; and "the initializer
takes $`m` units, more than the global's size, $`z`". A global has no
problem exactly when it is valid, so validity can be decided. The
checker collects the table's globals, defined functions and external
declarations once for all address lookups. The table has no global problems exactly when each of
its globals is valid.
:::
