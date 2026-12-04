import VersoManual
import Koan.Core.FloatArithLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the float arithmetic obligations,
which renders `Koan.Core.FloatArithLaws` (ADR-2026-11-05-2012). Each block
explains declarations of that module and pins their fingerprint; the build
fails when the Lean changes under it.
-/

#doc (Manual) "Float arithmetic obligations: readable blocks" =>

:::moduleDocs (fingerprint := "16399905110527747160")
:::

:::readable Koan.Core.fbinValues_ends Koan.Core.funaryValue_ends Koan.Core.fmaValues_ends (pin := Koan.Core.fbinValues) (pin := Koan.Core.funaryValue) (pin := Koan.Core.fmaValues) (fingerprint := "10004073346580850992")
*Theorem: the rules of the float arithmetic end.* On every operands and
under all flags, the rule of each float op of arithmetic ends: on defined
operands it is a float result, and on a poison operand it is
$`\mathsf{pure}~\mathsf{poison}`.
:::

:::readable Koan.Core.oneFloat Koan.Core.oneFloat_ok Koan.Core.oneFloat_of Koan.Core.oneFloat_not_ub Koan.Core.oneFloat_poison_isRefinedBy Koan.Core.oneFloat_defined (pin := Koan.Core.Ends) (fingerprint := "10753080732496329418")
*Definition and theorems: a rule that gives one float.* $`\mathrm{one}(s)`
runs $`s` and gives its value as the one result of an op. When $`s` ends:

* each way $`\mathrm{one}(s)` ends is a value $`v` of $`s`, as the one
  result, and each value of $`s` is one way it ends;
* it is never UB;
* $`\mathrm{one}(\mathsf{pure}~\mathsf{poison})` is refined by
  $`\mathrm{one}(s)`: a poison result is refined by every value.

A result vector of one defined float holds no poison.
:::

:::readable Koan.Core.fbin_propagatesPoison Koan.Core.fbin_returnsOnDefined Koan.Core.fbin_total Koan.Core.fbin_monotone Koan.Core.fbin_neverUB Koan.Core.fbin_makesNoPoison (pin := Koan.PropagatesPoison) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (fingerprint := "13000302995539177545")
*Theorem: $`\mathsf{fadd}`, $`\mathsf{fsub}`, $`\mathsf{fmul}`,
$`\mathsf{fdiv}`, $`\mathsf{frem}` and $`\mathsf{fmod}` are lawful, at
every format.* Under koan's execution
rules, each meets every obligation of an op that
{ref "The-koan-specification--Execution--Poison-classes"}[propagates poison],
and the obligations of a pure op:

* _Poison out_: on two operands of which one is poison, its one result is
  poison.
* _UB only by the op's own rules_: it is never UB, so the clause holds
  with nothing to check.
* _A result on defined operands_: on $`+0` and $`+0` it gives a result.
* _Totality_: it has a way to end on every two operands.
* _Monotonicity_: a poison operand gives poison, which every result
  refines, and defined operands are refined only by themselves.
* _No UB, and no poison without $`\mathsf{nnan}` and $`\mathsf{ninf}`_:
  it is never UB, and on defined operands, under flags that may not make
  poison, every result is defined, a NaN's bits and a zero of either sign
  included. With $`\mathsf{nnan}` or $`\mathsf{ninf}` the op declares
  that it may produce poison, so there is nothing to show.
:::

:::readable Koan.Core.funary_propagatesPoison Koan.Core.funary_returnsOnDefined Koan.Core.funary_total Koan.Core.funary_monotone Koan.Core.funary_neverUB Koan.Core.funary_makesNoPoison (pin := Koan.PropagatesPoison) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (fingerprint := "11601539109478342750")
*Theorem: $`\mathsf{fneg}`, $`\mathsf{fabs}` and $`\mathsf{sqrt}` are
lawful, at every format.* They meet the same obligations as the ops of two
operands, by the same reasons, on one operand: a poison operand gives
poison, $`+0` gives a result, every operand has a way to end, refined
operands give refined results, and none is ever UB or, without
$`\mathsf{nnan}` and $`\mathsf{ninf}`, gives poison on a defined operand.
:::

:::readable Koan.Core.fma_propagatesPoison Koan.Core.fma_returnsOnDefined Koan.Core.fma_total Koan.Core.fma_monotone Koan.Core.fma_neverUB Koan.Core.fma_makesNoPoison (pin := Koan.PropagatesPoison) (pin := Koan.ReturnsOnDefined) (pin := Koan.OpTotal) (pin := Koan.OpMonotone) (pin := Koan.NeverUBSetM) (pin := Koan.MakesNoPoisonSetM) (pin := Koan.Core.Op.denote?) (fingerprint := "14504465310905100357")
*Theorem: $`\mathsf{fma}` is lawful, at every format and rounding mode.* It meets the same
obligations on three operands: any poison operand gives poison, three
$`+0` give a result, every operand vector has a way to end, refined
operands give refined results, and it is never UB or, without
$`\mathsf{nnan}` and $`\mathsf{ninf}`, gives poison on defined operands.
:::

:::readable Koan.Core.fbinValues_map Koan.Core.funaryValue_map Koan.Core.fmaValues_map (pin := Koan.MonadMorphism.KeepsChoiceUB) (fingerprint := "9140175210753563773")
*Theorem: the rules in another monad.* For every monad morphism
$`\varphi` that
{ref "The-koan-specification--Execution--Monad-morphisms"}[keeps choice and UB],
$`\varphi` maps each rule of the float arithmetic in one monad, under
every flag, to the same rule in the other, since it maps the float result
each is built from (the section on what a float result may be). So in
`koan-ref`'s
{ref "The-koan-specification--Execution--Choice-trees"}[tree of choices]
each rule has as its set what it is in the set monad, and `koan-ref run`'s
modes give the spec's outcomes on the float arithmetic; and in the state
layer each rule is its rule in the set monad, keeping the memories.
:::
