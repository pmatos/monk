import VersoManual
import Koan.Sum.Lift
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on lifting an extension, which renders
`Koan.Sum.Lift` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "Lifting an extension: readable blocks" =>

:::moduleDocs (fingerprint := "14725913520183667496")
:::

:::readable Koan.Dialect.lift Koan.Dialect.lift.instDialectName Koan.Dialect.lift.instTyDenote Koan.Dialect.lift.instTyPoison Koan.Dialect.lift.instTyRefinement Koan.Dialect.lift.instDecidableEqOp Koan.Dialect.lift.instDecidableEqTy (fingerprint := "7011575522839648316")
*Definition: the lift of an extension.* Let $`e` be an extension written
over $`d`, the dialects it depends on, $`\iota` an inclusion of $`d`'s
types in those of a larger base $`B`, and $`\mu` a _memory map_, which
gives each memory of $`d` its name in $`B`. The lift $`e{\uparrow}_\iota`
has the ops of $`e` and the own types of $`e`, and $`e`'s name. Its own
types mean, are poison and refine as $`e`'s do, and its ops and types
compare as $`e`'s.

The lift names $`d`, $`\iota` and $`\mu`, so the classes below find them,
and $`B \boxplus e{\uparrow}_\iota` is a sum like any other.
:::

:::readable Koan.Dialect.lift.incl (fingerprint := "18194445661956721813")
*Definition: the types of the lift.* The types of $`e` over $`d`,
$`\mathrm{Ty}_d \uplus \mathrm{Ty}_e`, are included in those of the lift over
$`B`, $`\mathrm{Ty}_B \uplus \mathrm{Ty}_e`, by $`\iota` over $`e`'s own
types. This inclusion is written $`\hat\iota` below.
:::

:::readable Koan.Dialect.lift.projFuncType Koan.Dialect.lift.projContext Koan.Dialect.lift.projView (fingerprint := "188483269760949685")
*Definition: the context that the lift sees.* Each external declaration is available when its fixed parameter and result types project through the inclusion. It keeps its variadic flag. A function type of the lift
is one of $`e` over $`d` when all its types project by $`\hat\iota`. The
lift sees the symbols whose types project, and no other. It sees the op
context $`C` only when the result types of $`C` project:

$$`\mathrm{proj}(C) = (\mathrm{symtab}_C|_{d,e},\ \hat\iota^{-1}(r^*),\ \mathrm{layouts}_C,\ \mathrm{globals}_C,\ \mathrm{target}_C) \quad\text{when every } r \in \mathrm{results}_C \text{ projects}`

and has no context otherwise, and sees the layouts, globals, and target of $`C`. Its view of a host keeps the host's ops that
are $`e`'s, and the host's types that project.
:::

:::readable Koan.Dialect.lift.ValidOp Koan.Dialect.lift.instDecidableValidOp (fingerprint := "14013130631562608103")
*Definition: an op of the lift in a context.* An op $`q` of $`e` obeys its
rule in the context $`C` of the lift when the lift can see $`C` and $`q`
obeys $`e`'s rule there:

$$`\frac{\mathrm{proj}(C) = C' \qquad C' \vdash_{d.\mathrm{over}(e)} q~\text{valid}}{C \vdash_{B.\mathrm{over}(e\uparrow_\iota)} q~\text{valid}}`

This is the rule for a base op in a sum (ADR-2026-11-09-2353), with $`e` in
place of the base. It can be decided when $`e`'s rule can.
:::

:::readable Koan.Dialect.lift.instDialectSignature Koan.Dialect.lift.instDialectValidation Koan.Dialect.lift.instDecidableDialectValidation (fingerprint := "9895584928185393591")
*Definition: the signature and the rules of the lift.* An op of the lift
has $`e`'s signature, with its types included by $`\hat\iota`:

$$`\mathrm{sig}(q) = \hat\iota(t)^* \text{ where } \mathrm{sig}_{d.\mathrm{over}(e)}(q) = t^*`

and the same for its result types; it ends a block, has successors and
owns regions of kinds as in $`e`. A type of $`B` is valid, names a
memory, takes its units as a field and allows attributes after it in a
signature, as $`B` says, and an own type of $`e` as $`e` says. An op refers to the symbols that $`e`
says, carries the types that $`e` says, included by $`\hat\iota`, asks
the unit widths and the pointer widths that $`e` says, and obeys its rule as above. A function obeys $`e`'s function rule
through the lift's view. The lift registers $`e`'s region kinds, and a
region of one of them obeys $`e`'s rule for it through the lift's view;
so do $`e`'s kinds of item and an item of one of them.
Each rule can be decided when $`B`'s and $`e`'s can.
:::

:::readable Koan.Dialect.lift.liftMem Koan.Dialect.lift.liftMem_ofBase Koan.Dialect.lift.instDialectEffects Koan.Dialect.lift.instDialectMemOver (fingerprint := "5682465643927615563")
*Definition: the memories of the lift.* The memories of the lift over
$`B` are $`B`'s and $`e`'s own, $`M_B + O_e`. The lift's memory map sends
$`e`'s name for a memory $`x` of $`d` to $`\mu(x)`, and keeps $`e`'s own:

$$`\hat\mu(n) = \begin{cases} \mathsf{inl}\ \mu(x) & \text{if } \mathrm{split}(n) = \mathsf{inl}\ x \\ \mathsf{inr}\ o & \text{if } \mathrm{split}(n) = \mathsf{inr}\ o \end{cases}`

So $`\hat\mu(\mathrm{ofBase}(x)) = \mathsf{inl}\ \mu(x)`: the lift names
each memory of $`d` as $`B` does, and the memory has one name in
$`B \boxplus e{\uparrow}_\iota` (ADR-2026-11-09-2306). An op of the lift has
$`e`'s
{ref "The-koan-specification--Execution--Effect-sets"}[poison class and effects],
with its memories renamed by $`\hat\mu`. Its numbered memories are
$`B`'s. At a place of a signature, the lift declares $`B`'s effects at one
of $`B`'s types, in $`M_B`, and $`e`'s at one of $`e`'s own, renamed by
$`\hat\mu`.
:::

:::readable Koan.Dialect.lift.instDialectCall Koan.Dialect.lift.instDialectDenote (fingerprint := "1995880891235850705")
*Definition: how an op of the lift runs.* An op of the lift calls what it
calls in $`e`, and marks its arguments as it does there. It runs by $`e`'s rule on its
operands moved down across $`\hat\iota`, and its results move up:

$$`[\![q]\!](v^*) = \uparrow_{\hat\iota} [\![q]\!]_{d.\mathrm{over}(e)}(\downarrow_{\hat\iota} v^*)`

A terminator's exit is $`e`'s on the operands moved down, and so is the
rule of an op that picks its callee. What a call does at a place of a
signature is $`e`'s at one of $`e`'s own types, and nothing at one of
$`\mathit{big}`'s, which a sum gives to $`\mathit{big}`. This needs a monad,
not only a functor, to return a value unchanged.
:::

:::readable Koan.Dialect.lift.decodeOp Koan.Dialect.lift.tyAttr Koan.Dialect.lift.decodeTy Koan.Dialect.lift.instDialectText (fingerprint := "1543635996061009813")
*Definition: the text of the lift.* The lift writes each op as $`e` does.
It writes a type of $`B` as $`B` does, and an own type of $`e` as $`e`
does. It reads an op by projecting its operand and result types by
$`\hat\iota`, and reading it with $`e`. It reads a type $`a` with
$`\mathrm{dialect}(\mathrm{head}(a)) = n_e` with $`e`, which must read one
of its own types, and every other type with $`B`.
:::
