import VersoManual
import Koan.Execution.ExtCall
import KoanSpecSite.ReadableElab

open Verso.Genre Manual
open KoanSpecSite

/-!
The readable blocks of the section on the external-call rule, which renders
`Koan.Execution.ExtCall` (ADR-2026-11-05-2012). Each block explains
declarations of that module and pins their fingerprint; the build fails
when the Lean changes under it.
-/

#doc (Manual) "The external-call rule: readable blocks" =>

:::moduleDocs (fingerprint := "17398198386845503708")
:::

:::readable Koan.DialectExtCall (fingerprint := "18042849512650875328")
*Definition: the external-call rule.* A dialect's external-call rule in a
way of computing $`m` gives, for the symbol $`g` of an external
declaration, the arguments $`w_1, \dots, w_n` of a call, each a typed
value, and the call's result types $`r_1, \dots, r_k`, a computation in
$`m`, $`\mathrm{ext}(g, [w_1, \dots, w_n], [r_1, \dots, r_k])`, of the
call's results, each a typed value. The interpreter checks that the
results have the types $`r_1, \dots, r_k`.
:::

:::readable Koan.DialectRun (pin := Koan.DialectDenote) (fingerprint := "2307168330825757531")
*Definition: a dialect's semantics with its external-call rule.* The
semantics of a dialect's ops in $`m` together with its external-call rule
in $`m`. It is what the traced layer takes of a dialect, since there the
dialect gives the rule, and the world answers the call.
:::

:::readable Koan.extCallUB Koan.volatileAccessUB Koan.IsWorldStandIn Koan.extCall_setM (pin := Koan.instDialectExtCallSetM) (pin := Koan.MonadUB) (fingerprint := "14065895835487996997")
*Definition: the stand-in of the layers with no world.* In the set monad,
an external call is UB, with the reason "an external call has no meaning
without a world":
$$`\mathrm{ext}(g, \mathit{args}, \mathit{rs}) = \mathrm{ub}.`

*Theorem.* So the set monad's runs of a call to a declaration end in UB,
whatever the symbol, the arguments and the result types. Both world-free layers give a volatile access its own reason, “a volatile access has no meaning without a world”. The silent-path correspondence excludes both stand-in reasons.
:::

:::readable Koan.Extern.accepts (pin := Koan.Extern) (fingerprint := "14229035289025639509")
*Definition: a declaration accepts a call.* An external declaration with
the parameter types $`p_1, \dots, p_m` and the result types
$`r'_1, \dots, r'_l` accepts a call on operands of the types
$`t_1, \dots, t_n` for results of the types $`r_1, \dots, r_k` when
$`[r'_1, \dots, r'_l] = [r_1, \dots, r_k]` and

* $`[p_1, \dots, p_m] = [t_1, \dots, t_n]`, when the declaration is not
  variadic;
* $`[t_1, \dots, t_n]` starts with $`[p_1, \dots, p_m]`, so $`m \le n`
  and $`t_i = p_i` for each $`i \le m`, when it is variadic, ends in
  `...`: the operands after the first $`m` are its variadic arguments.
:::

:::readable Koan.Module.declares (pin := Koan.Extern.accepts) (fingerprint := "5012770495859248249")
*Definition: a module declares a symbol for a call.* A module $`M`
declares the symbol $`g` for operands of the types $`t_1, \dots, t_n` and
results of the types $`r_1, \dots, r_k` when one of its items is an
external declaration named $`g` that accepts a call on those types. The
interpreter hands a call of $`g` that names no function of $`M` to the
external-call rule only then; otherwise the call is stuck. A declaration
whose signature carries a marked place is framed at the world; see the
section on the frame of a marked external call.
:::

:::readable Koan.Module.externOf? (pin := Koan.Extern.accepts) (fingerprint := "6192701221243191534")
*Definition: the declaration that a module gives a call.* The declaration
that a module gives a symbol for operands of the types $`t_1, \dots, t_n`
and results of the types $`r_1, \dots, r_k` is the first external
declaration named by the symbol that accepts the call, if any. The frame
of a marked external call depends on that declaration's signature, so the
world's rule runs the call through it.
:::

:::readable Koan.Module.Unmarked Koan.Module.externOf?_some_mem Koan.Module.externOf?_name Koan.Module.marked_false_of_externOf? (pin := Koan.Module.externOf?) (fingerprint := "9096710854969493751")
*Definition: a module whose external declarations carry no marked place.*
`Module.Unmarked M` says no external declaration of $`M` has a marked
place, so no call to one runs the frame of a marked external call. The
core's declarations carry no marker before stage 4 of #53, so the
interpreter's callback theorems assume this interim property. Stage 5 runs
the frame in the reference machine and drops it from the machine's
theorems; #353 removes it from the rest. `externOf?_some_mem` says
the declaration that `externOf?` finds is an external item of the module,
`externOf?_name` says its symbol is the call's, and
`marked_false_of_externOf?` says it carries no marked place under
`Module.Unmarked`.
:::
