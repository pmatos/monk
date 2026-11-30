import VersoManual
import Koan.Sum.LiftTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the text of a lift, which renders
`Koan.Sum.LiftTextLaws` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The text of a lift: readable blocks" =>

:::moduleDocs (fingerprint := "16916651451815020202")
:::

:::readable Koan.Dialect.lift.lawfulName (fingerprint := "2073365008681084521")
*Theorem: the lift writes its words under its name.* Let $`e` write its
words under its name over $`d`, and let $`d`'s set be in $`B`'s. Then the
lift writes its words under its name over $`B`. Its words are $`e`'s, and
every dialect they name is in $`\mathrm{names}(d) \cdot n_e`, so in
$`\mathrm{names}(B) \cdot n_e`.
:::

:::readable Koan.Dialect.lift.lawfulText (fingerprint := "17937526288352698834")
*Theorem: the text of the lift is lawful.* Let $`B` and $`e` over $`d`
have
{ref "The-koan-specification--Text-format--Grammar"}[lawful text], let
$`B`'s words stay in its set, let $`e` write its words under its name, and
let $`n_e \notin \mathrm{names}(B)`. Then the lift over $`B` has lawful
text.

An op of $`e` is read back from its types included by $`\hat\iota`, which
project back to $`e`'s. A valid type of $`B` names no dialect outside
$`B`'s set, so not $`n_e`, and $`B` reads it back; a valid own type of
$`e` names $`n_e`, and $`e` reads it back.
:::

:::readable Koan.Dialect.lift.sum_lawfulText Koan.Dialect.lift.sum_validIsWellFormed Koan.Dialect.lift.sum_printThenParse (fingerprint := "16374395849647265321")
*Theorems: the round trip over a sum with a lift.* Under the conditions
above, with $`d`'s set in $`B`'s, $`B \boxplus e{\uparrow}_\iota` has
lawful text, every valid module of it is well formed, and
$`\mathrm{parse}(\mathrm{print}(m)) = m` for every well-formed module
$`m`. Each is the theorem for a sum, applied to the lift.
:::
