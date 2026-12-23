import Koan.Execution.CallDefaultsAt

/-!
# Relating two calls place by place

Several layers compare two interpreters by a relation between their
computations: a scripted run with a traced run, or a run with memory with
its path in the traced layer. A call is built from its hooks, its frame and
its callee's body, so a relation that pure values, stuck checks, binds and
frames keep also relates two calls, when it relates their hooks and their
callees' bodies (`Func.callWith_related`). A property of one interpreter is
the case where the relation ignores its second side.
-/

namespace Koan

variable {m n : Type → Type} [Monad m] [Monad n]

/-- A relation between the computations of two monads that pure values and
binds keep. -/
structure BindRelation (R : {α : Type} → m α → n α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), R (Pure.pure a) (Pure.pure a)
  bind : ∀ {α β : Type} {x : m α} {y : n α} {f : α → m β} {g : α → n β},
    R x y → (∀ a, R (f a) (g a)) → R (x >>= f) (y >>= g)

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DialectDenote d m] [DialectDenote d n]

/-- A relation between the computations of two interpreters relates what a
call does at each place of a signature. -/
structure HooksRelated (d : Dialect) [TyDenote d.Ty] [DialectSignature d] [DialectDenote d m]
    [DialectDenote d n] (R : {α : Type} → m α → n α → Prop) : Prop where
  resultSlot : ∀ (as : List Attr) (t : d.Ty),
    R (DialectDenote.resultSlot (m := m) as t) (DialectDenote.resultSlot (m := n) as t)
  enterArg : ∀ (as : List Attr) (t : d.Ty) (x : toType t),
    R (DialectDenote.enterArg (m := m) as t x) (DialectDenote.enterArg (m := n) as t x)
  leaveResult : ∀ (as : List Attr) (t : d.Ty) (slot : Option (toType t)) (x : toType t),
    R (DialectDenote.leaveResult (m := m) as t slot x) (DialectDenote.leaveResult (m := n) as t slot x)

variable {R : {α : Type} → m α → n α → Prop}

/-- A relation that pure values keep relates the default hooks. -/
theorem HooksRelated.of_default (hR : BindRelation (m := m) (n := n) R) (hm : HooksDefault d m)
    (hn : HooksDefault d n) : HooksRelated d (m := m) (n := n) R where
  resultSlot as t := by rw [hm.resultSlot, hn.resultSlot]; exact hR.pure _
  enterArg as t x := by rw [hm.enterArg, hn.enterArg]; exact hR.pure _
  leaveResult as t slot x := by rw [hm.leaveResult, hn.leaveResult]; exact hR.pure _

namespace HooksRelated

theorem resultSlots (h : HooksRelated d (m := m) (n := n) R) (hR : BindRelation (m := m) (n := n) R) :
    ∀ (ass : List (List Attr)) (ts : List d.Ty),
      R (Koan.resultSlots (m := m) ass ts) (Koan.resultSlots (m := n) ass ts)
  | as :: ass, t :: ts =>
    hR.bind (h.resultSlot as t) fun _ => hR.bind (h.resultSlots hR ass ts) fun _ => hR.pure _
  | [], _ => by simp only [Koan.resultSlots]; exact hR.pure _
  | _ :: _, [] => by simp only [Koan.resultSlots]; exact hR.pure _

theorem enterArgs (h : HooksRelated d (m := m) (n := n) R) (hR : BindRelation (m := m) (n := n) R) :
    ∀ (ass : List (List Attr)) (vs : List (DVal d)),
      R (Koan.enterArgs (m := m) ass vs) (Koan.enterArgs (m := n) ass vs)
  | as :: ass, ⟨t, x⟩ :: vs =>
    hR.bind (h.enterArg as t x) fun _ => hR.bind (h.enterArgs hR ass vs) fun _ => hR.pure _
  | [], _ => by simp only [Koan.enterArgs]; exact hR.pure _
  | _ :: _, [] => by simp only [Koan.enterArgs]; exact hR.pure _

variable [DecidableEq d.Ty]

theorem leaveResults (h : HooksRelated d (m := m) (n := n) R) (hR : BindRelation (m := m) (n := n) R) :
    ∀ (ass : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d)),
      R (Koan.leaveResults (m := m) ass slots vs) (Koan.leaveResults (m := n) ass slots vs)
  | as :: ass, slots, ⟨t, x⟩ :: vs =>
    hR.bind (h.leaveResult as t _ x) fun _ => hR.bind (h.leaveResults hR ass _ vs) fun _ => hR.pure _
  | [], _, _ => by simp only [Koan.leaveResults]; exact hR.pure _
  | _ :: _, _, [] => by simp only [Koan.leaveResults]; exact hR.pure _

end HooksRelated

variable [DecidableEq d.Ty] [MonadFrame m] [MonadFrame n]

/-- A relation between computations that may be stuck relates two calls of
one function on the same arguments when it relates their hooks and their
callees' bodies, and checks, binds and frames keep it. -/
theorem Func.callWith_related {Q : {α : Type} → ExceptT Stuck m α → ExceptT Stuck n α → Prop}
    (hR : BindRelation (m := m) (n := n) R) (hooks : HooksRelated d (m := m) (n := n) R)
    (hQ : BindRelation (m := ExceptT Stuck m) (n := ExceptT Stuck n) Q)
    (check : ∀ {α : Type} (e : Except Stuck α), Q (liftExcept e) (liftExcept e))
    (lift : ∀ {α : Type} {x : m α} {y : n α}, R x y → Q (ExceptT.lift x) (ExceptT.lift y))
    (frame : ∀ {α : Type} {x : ExceptT Stuck m α} {y : ExceptT Stuck n α},
      Q x y → Q (inFrame x) (inFrame y))
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck n (Result (List (DVal d) × Nat))}
    (h : ∀ g env os, Q (run g env os) (run' g env os)) (g : Func d) (args : List (DVal d)) :
    Q (Func.callWith run g args) (Func.callWith run' g args) := by
  rw [Func.callWith, Func.callWith]
  refine hQ.bind (check _) fun ⟨body, _⟩ => ?_
  dsimp only
  rw [Func.callBody, Func.callBody]
  refine hQ.bind (lift (hooks.resultSlots hR _ _)) fun slots => frame ?_
  refine hQ.bind (lift (hooks.enterArgs hR _ _)) fun args' => hQ.bind (h _ _ _) fun r => ?_
  cases r with
  | fuelExhausted => exact hQ.pure _
  | ret p => exact hQ.bind (lift (hooks.leaveResults hR _ _ _)) fun _ => hQ.pure _

omit [DecidableEq d.Ty] in
/-- A relation between computations that may be stuck relates two tail
calls of one function on the same arguments when it relates their hooks and
their callees' bodies, and binds and the frame of a tail call keep it. -/
theorem Func.tailBody_related {Q : {α : Type} → ExceptT Stuck m α → ExceptT Stuck n α → Prop}
    (hR : BindRelation (m := m) (n := n) R) (hooks : HooksRelated d (m := m) (n := n) R)
    (hQ : BindRelation (m := ExceptT Stuck m) (n := ExceptT Stuck n) Q)
    (lift : ∀ {α : Type} {x : m α} {y : n α}, R x y → Q (ExceptT.lift x) (ExceptT.lift y))
    (tail : ∀ {α : Type} {x : ExceptT Stuck m α} {y : ExceptT Stuck n α},
      Q x y → Q (inTail x) (inTail y))
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {run' : Func d → Env d → List (Operation d) → ExceptT Stuck n (Result (List (DVal d) × Nat))}
    (h : ∀ g env os, Q (run g env os) (run' g env os)) (g : Func d) (args : List (DVal d))
    (body : List (Operation d)) :
    Q (Func.tailBody run g args body) (Func.tailBody run' g args body) := by
  rw [Func.tailBody, Func.tailBody]
  exact tail (hQ.bind (lift (hooks.enterArgs hR _ _)) fun _ => h _ _ _)

end Koan
