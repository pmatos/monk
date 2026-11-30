import VersoManual
import Koan.Core.FloatOpTextLaws
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on how the float ops read back from
their spelling, which renders `Koan.Core.FloatOpTextLaws`
(ADR-2026-11-05-2012). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "The float ops read back: readable blocks" =>

:::moduleDocs (fingerprint := "17470216730925668612")
:::

:::readable Koan.Core.find_fpred_name Koan.Core.name_of_find_fpred (pin := Koan.Core.FPred.name) (pin := Koan.Core.FPred.all) (fingerprint := "2637226064471453723")
*Theorems: a float predicate is found by its name, and only by it.* For
every float predicate $`p`, looking $`\mathrm{name}(p)` up in the list of
the fourteen float predicates finds $`p`; and for every string $`s`, a
float predicate found by looking $`s` up has the name $`s`. The proofs of
the laws for $`\mathsf{fcmp}` use them.
:::

:::readable Koan.Core.decodeFcmpWith_eq Koan.Core.decodeFcmp_eq (pin := Koan.Core.decodeFcmp) (fingerprint := "3664059673670567608")
*Theorems: a comparison of floats decodes only from its own spelling.*
If $`\mathsf{fcmp}` decodes from the attributes $`a^*` and the types
$`t^*` and $`r^*`, the op it gives has its name, the attributes $`a^*`
and the operand and result types $`t^*` and $`r^*`. Its attributes are
the words of its fast-math flags and then its predicate, and the words
that reading takes back put the attributes back together. The proof
that the core dialect's text is lawful uses them for this op.
:::

:::readable Koan.Core.decodeFBin_eq Koan.Core.decodeFUnary_eq Koan.Core.decodeFma_eq (pin := Koan.Core.decodeFBin) (pin := Koan.Core.decodeFUnary) (pin := Koan.Core.decodeFma) (fingerprint := "6420191069165062478")
*Theorems: a float op of arithmetic decodes only from its own spelling.*
If $`\mathsf{fadd}`, $`\mathsf{fsub}`, $`\mathsf{fmul}`,
$`\mathsf{fdiv}`, $`\mathsf{frem}` or $`\mathsf{fmod}` decodes from the attributes $`a^*` and the types $`t^*`
and $`r^*`, as the section on
{ref "The-koan-specification--Text-format--Float-arithmetic-in-text"}[float arithmetic in text]
reads it, the op it gives has its name, the attributes $`a^*` and the
operand and result types $`t^*` and $`r^*`; and the same holds of
$`\mathsf{fneg}`, $`\mathsf{fabs}`, $`\mathsf{sqrt}` and $`\mathsf{fma}`.
Each op's attributes are the words of its fast-math flags and then its
own, its rounding mode for an op that rounds, and the words that reading
takes back put the attributes back together. The proof that every core op reads back, in the next section, uses them
for these ops.
:::

:::readable Koan.Core.decodeBitcast_eq (pin := Koan.Core.decodeBitcast) (fingerprint := "5107271275748432461")
*Theorem: a bit cast decodes only from its own spelling.* If
$`\mathtt{bitcast}` decodes from the attributes $`a^*` and the types
$`t^*` and $`r^*`, the op it gives, in either direction, is written
$`\mathtt{bitcast}`, has no attributes, so $`a^*` is empty, and has the
operand and result types $`t^*` and $`r^*`.
:::

:::readable Koan.Core.decodeIntToFloat_eq (pin := Koan.Core.decodeIntToFloat) (fingerprint := "13720601223093716887")
*Theorem: a conversion from an integer decodes only from its own
spelling.* If $`\mathtt{sitofp}` or $`\mathtt{uitofp}` decodes from the
attributes $`a^*` and the types $`t^*` and $`r^*`, the op it gives is
written with that name, has the attributes $`a^*`, which are
$`[\mathtt{round}(r)]` for the mode $`r` it carries, and has the operand
and result types $`t^*` and $`r^*`.
:::

:::readable Koan.Core.decodeFpext_eq Koan.Core.decodeFptrunc_eq (pin := Koan.Core.decodeFpext) (pin := Koan.Core.decodeFptrunc) (fingerprint := "6920312900413424272")
*Theorems: a conversion between formats decodes only from its own
spelling.* If $`\mathtt{fpext}` or $`\mathtt{fptrunc}` decodes from the
attributes $`a^*` and the types $`t^*` and $`r^*`, the op it gives is
written with that name, has the attributes $`a^*`, which are none for
$`\mathtt{fpext}` and $`[\mathtt{round}(r)]` for $`\mathtt{fptrunc}` with the mode $`r`,
and has the operand and result types $`t^*` and $`r^*`.
:::

:::readable Koan.Core.decodeFloatToInt_eq (pin := Koan.Core.decodeFloatToInt) (fingerprint := "54715278019192780")
*Theorem: a conversion to an integer decodes only from its own spelling.*
If $`\mathtt{fptosi}` or $`\mathtt{fptoui}` decodes from the attributes
$`a^*` and the types $`t^*` and $`r^*`, the op it gives is written with
that name, has the attributes $`a^*`, which are none, and has the operand
and result types $`t^*` and $`r^*`.
:::
