import VersoManual
import Koan.Core.Names
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the core's words, which renders
`Koan.Core.Names` (ADR-2026-11-05-2012). Each block explains declarations of
that module and pins their fingerprint; the build fails when the Lean
changes under it.
-/

#doc (Manual) "The core's words are bare: readable blocks" =>

:::moduleDocs (fingerprint := "3865973848762256562")
:::

:::readable Koan.wordDialect_eq_none (fingerprint := "550983621575958832")
*Theorem: a word with no $`.` names no dialect.* If $`w` holds no $`.`,
then $`\mathrm{dialect}(w) = \bot`.
:::

:::readable Koan.Core.attrsMap_bare Koan.Core.asmMemories_bare Koan.Core.asmEffect_bare Koan.Core.asmEffects_bare (fingerprint := "13734618053771965400")
*Theorems: an assembly block's attributes are bare.* A list of attributes
that each name no dialect names none. The memories that an effect of
$`\mathsf{asm}` names are integers, so each effect, and the effects of a
block, name no dialect.
:::

:::readable Koan.Core.instDialectSet Koan.Core.name_new Koan.Core.opName_bare Koan.Core.Attr.dialectsAll_append Koan.Core.opAttrs_bare Koan.Core.tyAttr_bare Koan.Core.lawfulDialectSet Koan.Core.instLawfulDialectSet (fingerprint := "13379809066141600706")
*Theorems: the core's words are bare.* The core dialect's set is empty:
$`\mathrm{names}(\mathrm{core}) = \epsilon`. No name of a core op holds a
$`.`, no word of a core op's attributes does (the flags, the fast-math
flags, the predicates and the constants $`\texttt{true}` and
$`\texttt{false}`; the dialects that attributes name, of two lists one
after the other, are those of the first and then the second), and no core type
does: $`\texttt{ptr}`, $`\texttt{ptr}(N)`, whose argument is an integer,
$`\texttt{i}N`, whose width is written in
decimal digits, the aliases $`\texttt{f16}`, $`\texttt{bf16}`,
$`\texttt{f32}`, $`\texttt{f64}` and $`\texttt{f128}`, and
$`\texttt{float}(e, m)`, whose arguments are integers. So the core's words name no dialect, and its words stay in
its empty set, and every dialect's name is new to the core.
:::
