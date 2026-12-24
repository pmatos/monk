import VersoManual
import Koan.Validation.Check
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the validation check, which renders
`Koan.Validation.Check` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The validation check: readable blocks" =>

:::moduleDocs (fingerprint := "4391450330307580218")
:::

:::readable Koan.DecidableDialectValidation (fingerprint := "6922779994551611431")
*Definition: a dialect whose own rules can be decided.* A dialect $`d` is
_decidable_ when there is an algorithm that tells, for every type $`t` of
$`d`, whether $`\vdash_d t~\text{valid}`, another that tells, for every
op context $`C` and op instance $`\mathit{op}`, whether
$`C \vdash_d \mathit{op}~\text{valid}`, and a third that tells, for every
function context $`C`, view $`v` and function $`f`, whether
$`C, v \vdash_d f~\text{valid}`, and a fourth that tells, for every view
$`v`, kind $`k`, function context $`C`, function $`f` and region $`r`,
whether $`C, v, f \vdash_d r : k~\text{valid}`, and a fifth that tells,
for every view $`v`, function context $`C` and item $`i` of a dialect's
kind, whether $`C, v \vdash_d i~\text{valid}`, and a sixth that tells,
for every table's layouts, place in a signature, type $`t` and list of
attributes $`a^*`, whether $`\vdash_d t~a^*~\text{valid}` there. These are the dialect's
{ref "The-koan-specification--Validation--Scope-and-symbols"}[own rules]; the
check runs the six algorithms wherever the rules ask them. A dialect that
registers no region kind decides the fourth by default: no region of a kind
of its own is valid. A dialect that registers no kind of item decides the
fifth in the same way, and a dialect that keeps the default rule for a
signature's attributes decides the sixth by whether $`a^*` is empty.

A function that breaks its dialect's rule over a whole function has no
place of its own to report, so the check reports the rule at its entry block,
with the location reference of that block's first op.

The check also compares types, so it asks that the dialect's types can be
compared for equality. Then so can its function types: $`t^* \to r^*`
equals $`t'^* \to r'^*` exactly when $`t^* = t'^*` and $`r^* = r'^*`, which
the check of a $`\mathsf{call}` uses.
:::

:::readable Koan.Problem (fingerprint := "1247858922948291683")
*Definition: a problem.* A _problem_ is one broken rule. It has a message,
in words for people, and says where the rule is broken, with each of these
when the rule is about one:

* the symbol of the function;
* the label of the block;
* the index of the op in its block, counting from 0;
* the op's location reference.

A rule about a block has the location reference of its first op, and a rule
about a label that names more than one block has that of the first such
block. Tools compare whether a module has problems, never their words.
:::

:::readable Koan.valueRef Koan.labelRef (pin := Koan.isName) (pin := Koan.isNameChar) (pin := Koan.isWordStart) (pin := Koan.isLetter) (pin := Koan.Text.quote) (fingerprint := "832102830000987381")
*Definition: how a problem writes a value and a label.* A problem writes
the value $`x` as the text does: `%x` when $`x` is a
{ref "The-koan-specification--Abstract-syntax--Modules___-functions___-blocks-and-ops"}[name],
one or more of the ASCII letters, the digits, `_` and `.`, and otherwise
`%` followed by $`x` in double quotes, escaped as a string of the
{ref "The-koan-specification--Text-format--Tokens"}[text format] is. A label
$`l` is written `^l`, or `^` followed by $`l` quoted, in the same way.

So a message holds no line break and no hidden character, whatever names
the module uses.
:::

:::readable Koan.Lookup Koan.Lookup.Agrees (fingerprint := "7773788403966400281")
*Definition: what the check of a function looks up, and when it agrees with
a context.* The check of a function asks six questions of its module:
the function type of a symbol, $`\mathrm{symtab}(s)`, whether the location
table has the reference $`r`, $`\mathrm{hasloc}(r)`, the layout of a
symbol, $`\mathrm{layouts}(s)`, and the memory of the global of a symbol,
$`\mathrm{globals}(s)`. The fifth question asks whether a declaration of the symbol satisfies a predicate on its signature, and the sixth gives the target
that its module declares. A function rule also asks for the attributes of
the results and of the parameters of the function of a symbol, the layout
of a symbol in full, and the entry of each memory. A _lookup_ answers
them; a module builds its lookup once, as hash tables, so that every
name lookup takes about constant time. A declaration query checks the candidates for that name.

A lookup _agrees_ with a
{ref "The-koan-specification--Validation--The-general-rules"}[module context]
$`C` when it gives the same symbol table, the same layouts, the same globals, the same declaration answers and the same target, and has exactly the references of $`C`:

$$`\mathrm{declarations} = \mathrm{declarations}_C \qquad \mathrm{symtab} = \mathrm{symtab}_C \qquad \mathrm{layouts} = \mathrm{layouts}_C \qquad \mathrm{globals} = \mathrm{globals}_C`

$$`\mathrm{hasloc}(r) \iff r \in \mathrm{locs}_C \ \text{ for every } r`

The theorems about the check of a function hold for every lookup that
agrees with the context the rules use.
:::
