import VersoManual
import Koan.Core.RuleMaps
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's rules in another monad,
which renders `Koan.Core.RuleMaps` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "The core's rules in another monad: readable blocks" =>

:::moduleDocs (fingerprint := "9297592007954850659")
:::

:::readable Koan.Core.freezeValue_map Koan.Core.ruleOfEv_map Koan.Core.exitOfEv_map (pin := Koan.MonadMorphism.KeepsChoiceUB) (pin := Koan.Core.freezeValue) (pin := Koan.Core.ruleOfEv) (pin := Koan.Core.exitOfEv) (fingerprint := "12522629805489152571")
*Theorem: the rules of `freeze`, the divisions and the terminators mean the
same in both monads.* For every monad morphism $`\varphi` that
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB],
$`\varphi` maps $`\mathsf{freeze}`'s rule on $`a` in $`m` to its rule on
$`a` in $`n`: $`a` itself, or bits chosen once when $`a` is poison. It maps
a {ref "The-koan-specification--Execution--Division-rules"}[division rule]
made from a function $`g` to a way to end, on every two operands of
$`\mathsf{i}w`, to the same rule in $`n`, and a
{ref "The-koan-specification--Execution--Branch-rules"}[terminator rule]
made from a way to end, such as $`\mathsf{cond\_br}`'s or
$`\mathsf{unreachable}`'s, to the same rule in $`n`: a result maps to the
same result, and UB to UB for the same reason.
:::

:::readable Koan.Core.denoteIn_mapsDenote (pin := Koan.Core.denoteIn) (pin := Koan.MonadMorphism.MapsDenote) (fingerprint := "15540710074575782610")
*Theorem: every core op means the same in both monads.* Let $`\varphi` be
a monad morphism from $`m` to $`n` that keeps choice and UB, and let
$`z_m` and $`z_n` say what an op with no rule does in $`m` and in $`n`, with
$`\varphi(z_m(p)) = z_n(p)` for every op $`p`. Then $`\varphi`
{ref "The-koan-specification--Execution--Monad-morphisms"}[maps] the core's
semantics in $`m` with $`z_m` to its semantics in $`n` with $`z_n`: for
every core op $`p` and operand vector $`\vec{v}`, it maps
$`\mathrm{denote}_p(\vec{v})` and $`\mathrm{exit}_p(\vec{v})` in $`m` to
those in $`n`, and the rule to pick a callee, $`z_m(p)`, to $`z_n(p)`, by
the hypothesis.

The proof goes op by op. An op whose rule gives its result at once maps by
$`\varphi(\mathsf{pure}~r) = \mathsf{pure}~r`. $`\mathsf{freeze}`, the
float arithmetic and the conversions map by the theorems on their rules,
since $`\varphi` keeps a choice of bits; the divisions, $`\mathsf{cond\_br}`
and $`\mathsf{unreachable}` map by the theorems above, since $`\varphi`
keeps UB; and an op with no rule, as $`\mathsf{call}`, maps by the
hypothesis on $`z_m` and $`z_n`.
:::
