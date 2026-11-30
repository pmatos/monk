import VersoManual
import Koan.Core.Rejects
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on a rejected function, which renders
`Koan.Core.Rejects` (ADR-2026-11-05-2012). Each block explains declarations
of that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "A rejected function: readable blocks" =>

:::moduleDocs (fingerprint := "16920432682520560742")
:::

:::readable Koan.Core.Rejects.deadBlock (pin := Koan.Core.op) (fingerprint := "17270747787593495823")
*Definition: a function with a block that no branch reaches.* The function
`@f` above, which the theorems below call $`f`, takes no parameters and
returns one $`\mathsf{i32}`. Its entry block `^entry` returns the constant
0, and its second block `^dead` returns the constant 1. Neither block has a
successor, so nothing jumps to `^dead`. Every op uses the location
reference 0.
:::

:::readable Koan.Core.Rejects.deadBlock_reachable (pin := Koan.Core.Rejects.deadBlock) (fingerprint := "1363911582404764324")
*Theorem: only the entry block of the function is reachable.* For every
label $`l`, if $`l` is
{ref "The-koan-specification--Validation--Dominance"}[reachable] in the
function $`f`, then $`l` is the label of `^entry`.

A path starts at the entry, and the function's graph has no edge, so no
path goes further. The next theorem needs it to show that `^dead`
is not reachable.
:::

:::readable Koan.Core.Rejects.deadBlock_rejected (fingerprint := "8663928651442609981")
*Theorem: validation rejects the function, in every module context.* For
every module context $`C`, the function $`f` is not
{ref "The-koan-specification--Validation--The-general-rules"}[valid] in
$`C`.

$$`\forall C.\ \neg\,(C \vdash f~\text{valid})`

A valid function has every block reachable, and `^dead` is not.
Since the rules are propositions, a rejection is a theorem, and this one
shows that the rule of reachability rejects a function that a checker of
types and dominance alone would accept.
:::
