import Koan.Execution.ExternalCallPlaces
import Koan.Execution.MemoryCallSteps
import Koan.Execution.MemoryModes

/-!
Facts about one step of the spec's interpreter, `Func.runOps`, in any monad,
that `KoanRef.Machine` builds on
(`docs/decisions/koan-ref-fast-paths.md#running`). The machine runs them in the
state layer over the tree of choices.

* One equation for each case of `Func.runOps`'s definition. Each says what
  the run does after the step through `afterExit`, `afterDenote`, `callAt`
  or `afterPick`, the spec's computation of the rest of the run after a
  terminator exits, after an op gives its results, at a call of a symbol on
  some arguments, and after an op's rule picks its callee (#48); a tail
  call (ADR-2026-11-09-1553) through `tailAt` and `afterTailPick`; and
  `callAt` through `afterExt` and `afterCall`, after an external call gives
  its values and after a callee returns.
* A run depends on its environment only through what the environment
  gives each name (`KoanRef.StepsCongr`).
-/

namespace KoanRef.Machine

open Koan

variable {d : Dialect} [TyDenote d.Ty]

/-- Two environments that give every name the same value. -/
def Same (e₁ e₂ : Env d) : Prop := ∀ x, e₁.lookup x = e₂.lookup x

theorem Same.refl (e : Env d) : Same e e := fun _ => rfl

theorem Same.symm {e₁ e₂ : Env d} (h : Same e₁ e₂) : Same e₂ e₁ := fun x => (h x).symm

theorem Same.trans {e₁ e₂ e₃ : Env d} (h₁ : Same e₁ e₂) (h₂ : Same e₂ e₃) : Same e₁ e₃ :=
  fun x => (h₁ x).trans (h₂ x)

theorem Same.append (l : Env d) {e₁ e₂ : Env d} (h : Same e₁ e₂) : Same (l ++ e₁) (l ++ e₂) :=
  fun x => by rw [List.lookup_append, List.lookup_append, h x]

theorem value_congr {e₁ e₂ : Env d} (h : Same e₁ e₂) : e₁.value = e₂.value := by
  funext x
  unfold Env.value
  rw [h x]

/-- Two results of a step that gives an environment agree: the same error,
or the same value with environments that give every name the same value. -/
def Agree {α : Type} : Except Stuck (α × Env d) → Except Stuck (α × Env d) → Prop
  | .ok (a, e₁), .ok (b, e₂) => a = b ∧ Same e₁ e₂
  | .error e, .error e' => e = e'
  | _, _ => False

theorem bind_eq (env : Env d) (names : List Name) (vs : List (DVal d)) (why : String) :
    env.bind names vs why =
      if names.length = vs.length then .ok (names.zip vs ++ env) else .error ⟨why⟩ := rfl

variable [DecidableEq d.Ty]

theorem operands_congr {e₁ e₂ : Env d} (h : Same e₁ e₂) :
    ∀ (ts : List d.Ty) (xs : List Name), e₁.operands ts xs = e₂.operands ts xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | t :: ts, x :: xs => by
    simp only [Env.operands, value_congr h, operands_congr h ts xs]

theorem jump_congr (f : Func d) {e₁ e₂ : Env d} (h : Same e₁ e₂) (succs : List Succ) (i : Nat) :
    Agree (f.jump e₁ succs i) (f.jump e₂ succs i) := by
  unfold Func.jump
  rw [value_congr h]
  cases succs[i]? with
  | none => simp only [Agree, stuck]
  | some s =>
    dsimp only
    cases f.block? s.label with
    | none => simp only [Agree, stuck]
    | some b =>
      dsimp only
      cases s.args.mapM e₂.value with
      | error e => simp only [Agree, bind, Except.bind]
      | ok vs =>
        simp only [bind, Except.bind, bind_eq]
        by_cases hl : (b.params.map (·.1)).length = vs.length
        · by_cases ht : vs.map (·.1) = b.params.map (·.2)
          · simp only [hl, ht, ite_true, Agree, pure, Except.pure, true_and]
            exact Same.append _ h
          · simp only [hl, ht, ite_true, ite_false, Agree, stuck]
        · simp only [hl, ite_false, Agree]

variable [DialectSignature d] [DialectCall d] {m : Type → Type} [Monad m] [MonadFrame m]
  [DialectDenote d m] [interaction : CallInteraction d m]

omit [DialectCall d] [MonadFrame m] interaction in
/-- What a call gives for its callee's result: a return's values through
the places of the call's results, whose attributes are `as` and slots
`slots`, and running out of fuel as it is (`Func.callBody`'s last step). -/
def leaveRet (as : List (List Attr)) (slots : List (Option (DVal d))) :
    Result (List (DVal d) × Nat) → ExceptT Stuck m (Result (List (DVal d) × Nat))
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs, k) => do
    let ws ← ExceptT.lift (leaveResults as slots vs)
    pure (.ret (ws, k))

/-- The spec's computation of the rest of a run of `f` after its
terminator `o`, on the operands `args`, exits to `x`, with `n` steps
left. -/
def afterExit (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (args : HVector toType (sig o.op)) (x : Exit) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  match x with
  | .ret =>
    if sig o.op = f.results then pure (.ret (args.toDVals, n))
    else liftExcept (stuck "the function returns values of types other than its result types")
  | .goto i => do
    let (b, env') ← liftExcept (f.jump env o.succs i)
    Func.runOps M n f env' b.body

/-- The spec's computation of the rest of a run of `f` after the op `o`,
which is not a terminator and calls no function, gives `rs`, with the ops
`os` after it and `n` steps left. -/
def afterDenote (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (rs : HVector toType (returnTypes o.op)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) := do
  let env' ← liftExcept (env.bind (o.results.map (·.1)) rs.toDVals
    "an op names a number of results other than it gives")
  Func.runOps M n f env' os

/-- The spec's computation of the rest of a run of `f` after its call `o`
to the external declaration `@s` gives the values `vs`, with the ops `os`
after it and `n` steps left. -/
def afterExt (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (s : Name) (vs : List (DVal d)) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  if vs.map (·.1) = returnTypes o.op then do
    let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
      "an op names a number of results other than it gives")
    Func.runOps M n f env' os
  else liftExcept (stuck s!"@{s} gives values of types other than its call's result types")

/-- The spec's computation of the rest of a run of `f` after its call `o`
to `@s` gives `r`, with the ops `os` after it and `n` steps left after the
call's own step. -/
def afterCall (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (s : Name) :
    Result (List (DVal d) × Nat) → ExceptT Stuck m (Result (List (DVal d) × Nat))
  | .fuelExhausted => pure .fuelExhausted
  | .ret (vs, k) =>
    if vs.map (·.1) = returnTypes o.op then do
      let env' ← liftExcept (env.bind (o.results.map (·.1)) vs
        "an op names a number of results other than it gives")
      Func.runOps M (min k n) f env' os
    else liftExcept (stuck s!"@{s} returns values of types other than its call's result types")

/-- The spec's computation of a call `o` of `f` to `@s` on the arguments
`cargs`, of the types `ts`, with the ops `os` after it and `n` steps left
for the callee: it enters the function `@s` names, or runs the external-call
rule of the declaration it names, or is stuck. -/
def callAt (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (s : Name) {ts : List d.Ty} (cargs : HVector toType ts) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  match M.func? s with
  | some g =>
    Func.callWith (fun g env os => Func.runOps M n g env os) g cargs.toDVals >>=
      afterCall M n f env o os s
  | none =>
    if M.declares s ts (returnTypes o.op) then
      match interaction with
      | .atomic call => ExceptT.lift (call s cargs.toDVals (returnTypes o.op)) >>= afterExt M n f env o os s
      | .interact apply => do
        let enter := fun k (_hk : k ≤ n) (target : Func d) (vs : List (DVal d)) =>
          Func.callWith (fun g env os => Func.runOps M k g env os) target vs
        match ← CallInteraction.interactCall apply M s ts cargs.toDVals (returnTypes o.op) (siteAttrs o.op) n
            enter with
        | .fuelExhausted => pure .fuelExhausted
        | .ret (vs,k) => afterExt M (min k n) f env o os s vs
    else liftExcept (stuck s!"@{s} is not a function or a declaration of the call's types")

/-- The spec's computation of the rest of a run of `f` after the rule of its
op `o`, on the operands `args`, picks the symbol `@s`, with the ops `os`
after it and `n` steps left after the op's own: with no step left for the
call, the run runs out of fuel; otherwise it calls `@s` on the operands but
the first. -/
def afterPick (M : Module d) (n : Nat) (f : Func d) (env : Env d) (o : Operation d)
    (os : List (Operation d)) (args : HVector toType (sig o.op)) (s : Name) :
    ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  match n with
  | 0 => pure .fuelExhausted
  | n + 1 => callAt M n f env o os s args.tail

/-- The spec's computation of a tail call of `f` to `@s` on the arguments
`cargs`, of the types `ts`, with `n` steps left for the callee
(ADR-2026-11-09-1553): it enters the function `@s` names in its caller's
place, its caller's frame left and a fresh one entered, or is stuck. -/
def tailAt (M : Module d) (n : Nat) (f : Func d) (s : Name) {ts : List d.Ty}
    (cargs : HVector toType ts) : ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  match M.func? s with
  | some g =>
    if g.results = f.results then do
      let (body, _) ← liftExcept (g.enter cargs.toDVals)
      Func.tailBody (fun g env os => Func.runOps M n g env os) g cargs.toDVals body
    else liftExcept (stuck s!"@{s} returns values of types other than its caller's result types")
  | none => liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs")

/-- The spec's computation of the rest of a run of `f` after the rule of its
tail call picks the symbol `@s`, on the operands but the first `cargs`, with
`n` steps left after the op's own: with no step left for the call, the run
runs out of fuel; otherwise it tail-calls `@s`. -/
def afterTailPick (M : Module d) (n : Nat) (f : Func d) {ts : List d.Ty}
    (cargs : HVector toType ts) (s : Name) : ExceptT Stuck m (Result (List (DVal d) × Nat)) :=
  match n with
  | 0 => pure .fuelExhausted
  | n + 1 => tailAt M n f s cargs

/-! # One equation for each case of `Func.runOps` -/

section Equations

variable {M : Module d} {n : Nat} {f : Func d} {env : Env d} {o : Operation d}
  {os : List (Operation d)}

theorem runOps_zero : Func.runOps (m := m) M 0 f env os = pure .fuelExhausted := by
  simp [Func.runOps]

theorem runOps_nil : Func.runOps (m := m) M (n + 1) f env [] =
    liftExcept (stuck "a block ends without a terminator") := by
  simp [Func.runOps]

theorem runOps_region [LawfulMonad m] (h : o.ownsCoreRegion = true) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      liftExcept (stuck "an op owns a region of the core's kind, and no rule runs one") := by
  rw [Func.runOps]
  simp only [h, ite_true, stuck, liftExcept_error_bind]

variable {args : HVector toType (sig o.op)}

theorem runOps_operands [LawfulMonad m] (h : o.ownsCoreRegion = false) {e : Stuck}
    (ha : env.operands (sig o.op) o.operands = .error e) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) = liftExcept (.error e) := by
  rw [Func.runOps]
  simp only [h, ha, Bool.false_eq_true, ↓reduceIte, liftExcept_error_bind]

theorem runOps_follows [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = true)
    (hos : (!os.isEmpty) = true) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      liftExcept (stuck "an op follows the terminator of its block") := by
  rw [Func.runOps]
  simp only [h, ha, hT, hos, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind, stuck,
    liftExcept_error_bind]

theorem runOps_exit [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = true)
    (hos : (!os.isEmpty) = false) (hc : callee? o.op = none) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      ExceptT.lift (DialectDenote.exit o.op args) >>= afterExit M n f env o args := by
  rw [Func.runOps]
  simp only [h, ha, hT, hos, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind, stuck]
  rfl

theorem runOps_tail [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = true)
    (hos : (!os.isEmpty) = false) {s : Name} (hc : callee? o.op = some (.fixed s)) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) = tailAt M n f s args := by
  rw [Func.runOps]
  simp only [h, ha, hT, hos, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind, stuck]
  rfl

theorem runOps_tailPick [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = true)
    (hos : (!os.isEmpty) = false) (hc : callee? o.op = some .picked) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      ExceptT.lift (DialectDenote.pick o.op (M.tailCallable (sig o.op).tail f.results f.resultAttrsAll) args) >>=
        afterTailPick M n f args.tail := by
  rw [Func.runOps]
  simp only [h, ha, hT, hos, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind, stuck]
  rfl

theorem runOps_denote [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = false)
    (hc : callee? o.op = none) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      ExceptT.lift (DialectDenote.denote o.op args) >>= afterDenote M n f env o os := by
  rw [Func.runOps]
  simp only [h, ha, hT, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind]
  rfl

theorem runOps_fixed [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = false)
    {s : Name} (hc : callee? o.op = some (.fixed s)) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) = callAt M n f env o os s args := by
  rw [Func.runOps]
  simp only [h, ha, hT, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind]
  rfl

theorem runOps_pick [LawfulMonad m] (h : o.ownsCoreRegion = false)
    (ha : env.operands (sig o.op) o.operands = .ok args) (hT : isTerminator o.op = false)
    (hc : callee? o.op = some .picked) :
    Func.runOps (m := m) M (n + 1) f env (o :: os) =
      ExceptT.lift (DialectDenote.pick o.op (M.callable (sig o.op).tail (returnTypes o.op)) args) >>=
        afterPick M n f env o os args := by
  rw [Func.runOps]
  simp only [h, ha, hT, hc, Bool.false_eq_true, ↓reduceIte, liftExcept_ok_bind]
  rfl

variable {s : Name} {ts : List d.Ty} {cargs : HVector toType ts}

theorem callAt_noFunc (hg : M.func? s = none) (hd : M.declares s ts (returnTypes o.op) = false) :
    callAt (m := m) M n f env o os s cargs =
      liftExcept (stuck s!"@{s} is not a function or a declaration of the call's types") := by
  simp only [callAt, hg, hd, Bool.false_eq_true, ↓reduceIte]

omit interaction in
theorem callAt_ext [DialectExtCall d m] (hg : M.func? s = none) (hd : M.declares s ts (returnTypes o.op) = true) :
    callAt (interaction := defaultCallInteraction) (m := m) M n f env o os s cargs =
      ExceptT.lift (DialectExtCall.extCall s cargs.toDVals (returnTypes o.op)) >>=
        afterExt (interaction := defaultCallInteraction) M n f env o os s := by
  simp only [callAt, hg, hd, ↓reduceIte]

theorem callAt_enter [LawfulMonad m] {g : Func d} (hg : M.func? s = some g) {e : Stuck}
    (he : g.enter cargs.toDVals = .error e) :
    callAt (m := m) M n f env o os s cargs = liftExcept (.error e) := by
  simp only [callAt, hg, Func.callWith_error he, liftExcept_error_bind]

omit interaction [DialectCall d] in
/-- A call whose callee can be entered makes its results' slots, then, in a
frame of its own, gives the callee its arguments, runs its body and gives
the call's results (#53's stage 3d-3: the machine runs each of these). -/
theorem callWith_ok_eq [LawfulMonad m]
    {run : Func d → Env d → List (Operation d) → ExceptT Stuck m (Result (List (DVal d) × Nat))}
    {g : Func d} {args : List (DVal d)} {body : List (Operation d)} {genv : Env d}
    (he : g.enter args = .ok (body, genv)) :
    Func.callWith run g args =
      ExceptT.lift (resultSlots g.resultAttrsAll g.results) >>= fun slots => inFrame
        (ExceptT.lift (enterArgs g.paramAttrsAll args) >>= fun a =>
          run g (g.bindParams a) body >>= leaveRet g.resultAttrsAll slots) :=
  (Func.callWith_ok he).trans (by rw [Func.callBody]; rfl)

theorem callAt_call [LawfulMonad m] {g : Func d} (hg : M.func? s = some g)
    {body : List (Operation d)} {genv : Env d} (he : g.enter cargs.toDVals = .ok (body, genv)) :
    callAt (m := m) M n f env o os s cargs =
      ExceptT.lift (resultSlots g.resultAttrsAll g.results) >>= fun slots => inFrame
        (ExceptT.lift (enterArgs g.paramAttrsAll cargs.toDVals) >>= fun a =>
          Func.runOps M n g (g.bindParams a) body >>= leaveRet g.resultAttrsAll slots) >>=
            afterCall M n f env o os s := by
  simp only [callAt, hg, callWith_ok_eq he, bind_assoc]

theorem tailAt_noFunc (hg : M.func? s = none) :
    tailAt (m := m) M n f s cargs =
      liftExcept (stuck s!"@{s} is not a function of the module, which a tail call needs") := by
  simp only [tailAt, hg]

theorem tailAt_results {g : Func d} (hg : M.func? s = some g) (hr : ¬g.results = f.results) :
    tailAt (m := m) M n f s cargs =
      liftExcept (stuck s!"@{s} returns values of types other than its caller's result types") := by
  simp only [tailAt, hg, hr, ↓reduceIte]

theorem tailAt_enter [LawfulMonad m] {g : Func d} (hg : M.func? s = some g)
    (hr : g.results = f.results) {e : Stuck} (he : g.enter cargs.toDVals = .error e) :
    tailAt (m := m) M n f s cargs = liftExcept (.error e) := by
  simp only [tailAt, hg, hr, he, ↓reduceIte, liftExcept_error_bind]

theorem tailAt_tail [LawfulMonad m] {g : Func d} (hg : M.func? s = some g)
    (hr : g.results = f.results) {body : List (Operation d)} {genv : Env d}
    (he : g.enter cargs.toDVals = .ok (body, genv)) :
    tailAt (m := m) M n f s cargs = inTail (ExceptT.lift (enterArgs g.paramAttrsAll cargs.toDVals) >>=
      fun a => Func.runOps M n g (g.bindParams a) body) := by
  simp only [tailAt, hg, hr, he, ↓reduceIte, liftExcept_ok_bind, Func.tailBody]

end Equations

end KoanRef.Machine
