import Koan.Execution.CallRelation
import Koan.Execution.ExternalCallPlaces

/-!
# Relating two interactive external calls

An interactive external call is the world's rule itself for an unmarked
declaration, and the world's rule inside the frame of #53 for a marked one
(`Func.extCallAwait`). That frame is built as a call's is, from the hooks of
the declaration's signature, a frame and the world's rule, so a relation
that relates calls (`Func.callWith_related`) relates two interactive calls
too, when it relates the world's rules on every arguments and result types
(`CallInteraction.interactCall_related`). The theorems that follow a run
through the world's callbacks use it at a marked declaration (#353).
-/

namespace Koan

variable {m n : Type → Type} [Monad m] [Monad n]
  {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d m]
  [DialectDenote d n] [MonadFrame m] [MonadFrame n]
  {R : {α : Type} → m α → n α → Prop}

/-- A relation that relates calls relates two interactive calls of one
symbol, on the same arguments and result types, when it relates the world's
rules of the two layers on every symbol, arguments and result types: the
slots, copies and results of a marked declaration's frame are related by
the hooks, and the world's answer by the rules. The budgets and the
callbacks' entries of the two calls may differ. -/
theorem CallInteraction.interactCall_related
    {Q : {α : Type} → ExceptT Stuck m α → ExceptT Stuck n α → Prop}
    (hR : BindRelation (m := m) (n := n) R) (hooks : HooksRelated d (m := m) (n := n) R)
    (hQ : BindRelation (m := ExceptT Stuck m) (n := ExceptT Stuck n) Q)
    (check : ∀ {α : Type} (e : Except Stuck α), Q (liftExcept e) (liftExcept e))
    (lift : ∀ {α : Type} {x : m α} {y : n α}, R x y → Q (ExceptT.lift x) (ExceptT.lift y))
    (frame : ∀ {α : Type} {x : ExceptT Stuck m α} {y : ExceptT Stuck n α},
      Q x y → Q (inFrame x) (inFrame y))
    {apply : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m) → BodyResult d m}
    {apply' : Module d → Name → List d.Ty → List (DVal d) → List d.Ty → (fuel : Nat) →
      ((k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d n) → BodyResult d n}
    {M : Module d} {name : Name} {ts : List d.Ty} {args : List (DVal d)} {rs : List d.Ty}
    {site : List (List Attr)} {fuel fuel' : Nat} {enter : (k : Nat) → k ≤ fuel → Func d → List (DVal d) → BodyResult d m}
    {enter' : (k : Nat) → k ≤ fuel' → Func d → List (DVal d) → BodyResult d n}
    (h : ∀ name args rs, Q (apply M name ts args rs fuel enter) (apply' M name ts args rs fuel' enter')) :
    Q (CallInteraction.interactCall apply M name ts args rs site fuel enter)
      (CallInteraction.interactCall apply' M name ts args rs site fuel' enter') := by
  unfold CallInteraction.interactCall
  split
  · next e _ =>
    unfold Func.extCallAwait
    split
    · refine hQ.bind (lift (hooks.resultSlots hR _ _)) fun slots => frame ?_
      refine hQ.bind (lift (hooks.enterArgs hR _ _)) fun args' => hQ.bind (h _ _ _) fun r => ?_
      cases r with
      | fuelExhausted => exact hQ.pure _
      | ret p =>
        dsimp only
        split
        · exact hQ.bind (lift (hooks.leaveResults hR _ _ _)) fun _ => hQ.pure _
        · exact check _
    · exact h _ _ _
  · exact h _ _ _

end Koan
