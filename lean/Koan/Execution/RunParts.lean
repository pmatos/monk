import Koan.Execution.Callback
import Koan.Validation.Scope
import Koan.Syntax.FuncAttrs

/-!
# Environments, jumps and entering a function

The parts that the interpreter's run is built from, in the next section: the
environment that holds the values a run has defined, the operands of an op
looked up in it, the jump to a successor, the function of a module with a
symbol, the symbols that a run can call, and where the run of a function
starts. Each part checks what it needs, and a path that fails a check is
stuck, with a reason for people.
-/

namespace Koan

/-- The values of a vector, each with its type. -/
def HVector.toDVals {Ty : Type} [TyDenote Ty] : {ts : List Ty} → HVector toType ts →
    List ((t : Ty) × ⟦t⟧)
  | [], .nil => []
  | t :: _, .cons v vs => ⟨t, v⟩ :: HVector.toDVals vs

variable {d : Dialect} [TyDenote d.Ty]

/-- The values a run has defined, by name, the latest first. -/
abbrev Env (d : Dialect) [TyDenote d.Ty] := List (Name × DVal d)

/-- A path that is stuck, for a reason. -/
def stuck (reason : String) : Except Stuck α := .error ⟨reason⟩

/-- The value of the name `x`: its latest definition. -/
def Env.value (env : Env d) (x : Name) : Except Stuck (DVal d) :=
  match env.lookup x with
  | some v => pure v
  | none => stuck s!"%{x} is not defined"

/-- Binds names to values, one each, or is stuck for `why`. -/
def Env.bind (env : Env d) (names : List Name) (vs : List (DVal d)) (why : String) :
    Except Stuck (Env d) :=
  if names.length = vs.length then pure (names.zip vs ++ env) else stuck why

variable [DecidableEq d.Ty]

/-- The values of the names `xs`, one for each type of `ts`. -/
def Env.operands (env : Env d) : (ts : List d.Ty) → List Name → Except Stuck (HVector toType ts)
  | [], [] => pure .nil
  | t :: ts, x :: xs => do
    let ⟨t', v⟩ ← env.value x
    if h : t' = t then pure (.cons (h ▸ v) (← env.operands ts xs))
    else stuck s!"%{x} does not have the operand's type"
  | _, _ => stuck "an op has a number of operands other than its op instance takes"

/-- The block that control goes to on `goto i` from a terminator with
successors `succs`, with its arguments bound to the values that the `i`th
successor passes. -/
def Func.jump (f : Func d) (env : Env d) (succs : List Succ) (i : Nat) :
    Except Stuck (Block d × Env d) := do
  let some s := succs[i]? | stuck s!"the terminator has no successor {i}"
  let some b := f.block? s.label | stuck s!"^{s.label} is not a block of the function"
  let vs ← s.args.mapM env.value
  let env' ← env.bind (b.params.map (·.1)) vs
    s!"^{s.label} takes a number of arguments other than its successor passes"
  if vs.map (·.1) = b.params.map (·.2) then pure (b, env')
  else stuck s!"^{s.label} takes arguments of types other than its successor passes"

variable [DialectSignature d] [DialectCall d] {m : Type → Type} [Monad m] [MonadFrame m]
  [DialectDenote d m] [DialectExtCall d m]

/-- The function of the module `M` whose symbol is `s`. -/
def Module.func? (M : Module d) (s : Name) : Option (Func d) :=
  M.funcs.find? (·.name == s)

omit [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] in
/-- A symbol that names no function of the target module names none of the
source either, when each symbol names the same function in both or
functions in both. -/
theorem Module.func?_none_of_calls {M M' : Module d} {P : Func d → Func d → Prop}
    (h : ∀ s, M'.func? s = M.func? s ∨
      ∃ g g', M.func? s = some g ∧ M'.func? s = some g' ∧ P g g')
    {s : Name} (hg : M'.func? s = none) : M.func? s = none := by
  rcases h s with h | ⟨_, _, _, h, _⟩
  · exact h.symm.trans hg
  · exact absurd (h.symm.trans hg) (by simp)

/-- The module `M` can call the symbol `s` on arguments of the types `ts`
for results of the types `rs`: `s` names a function of `M` that takes
`ts` and gives `rs`, or, when it names no function of `M`, an external
declaration that accepts the call. The rule of an op whose callee is picked
is given this test (#48). -/
def Module.callable (M : Module d) (ts rs : List d.Ty) (s : Name) : Bool :=
  match M.func? s with
  | some g => g.params.map (·.2) == ts && g.results == rs
  | none => M.declares s ts rs

/-- The symbol `s` names a function of the module `M` that takes `ts` and
gives `rs`: what a direct tail call from a function whose results are of
the types `rs` needs at run time. A tail call's callee is a function of the
module, whose frame takes the caller's place (ADR-2026-11-09-1553). A
direct tail call's callee also marks the caller's marked results, which
validation checks (`Core.calleeMarkersOk`). -/
def Module.tailTyped (M : Module d) (ts rs : List d.Ty) (s : Name) : Bool :=
  match M.func? s with
  | some g => g.params.map (·.2) == ts && g.results == rs
  | none => false

/-- The extension marker that the dialect gives each place of a signature,
of the types `ts` with the attributes `as`. -/
def extMarkers (ts : List d.Ty) (as : List (List Attr)) : List (Option Bool) :=
  List.zipWith extMarker? ts as

/-- The module `M` can tail-call the symbol `s` on arguments of the types
`ts` from a function whose results are of the types `rs`, with the result
attributes `as`: `s` names a function of `M` that takes `ts`, gives `rs`,
and marks each result that `as` marks with the same extension marker
(`extMarker?`, the core's `sext` and `zext`). The rule of a tail call whose
callee is picked is given this test, so a pick of a function whose markers
disagree with the caller's is UB: the human ruled so on 2026-12-09 (#248,
option C). -/
def Module.tailCallable (M : Module d) (ts rs : List d.Ty) (as : List (List Attr))
    (s : Name) : Bool :=
  match M.func? s with
  | some g => g.params.map (·.2) == ts && g.results == rs &&
      markersAgree (extMarkers rs as) (extMarkers g.results g.resultAttrsAll)
  | none => false

omit [DialectSignature d] [TyDenote d.Ty] in
/-- A symbol that the module can tail-call names a function of the types
that the call needs. -/
theorem Module.tailTyped_of_tailCallable {M : Module d} {ts rs : List d.Ty}
    {as : List (List Attr)} {s : Name} (h : M.tailCallable ts rs as s = true) :
    M.tailTyped ts rs s = true := by
  unfold Module.tailCallable at h
  unfold Module.tailTyped
  cases hg : M.func? s with
  | none => rw [hg] at h; cases h
  | some g =>
    rw [hg] at h
    simp only [Bool.and_eq_true] at h ⊢
    exact h.1

omit [DialectSignature d] [DialectCall d] in
omit [TyDenote d.Ty] [DecidableEq d.Ty] in
/-- A symbol that names a function of the source module and one of the
target names functions of the same result types, when each symbol names
the same function in both, or functions in both whose result types agree. -/
theorem Module.results_of_calls {M M' : Module d} {P : Func d → Func d → Prop}
    (h : ∀ s, M'.func? s = M.func? s ∨
      ∃ g g', M.func? s = some g ∧ M'.func? s = some g' ∧ P g g')
    (hp : ∀ g g', P g g' → g'.results = g.results) {s : Name} {g g' : Func d}
    (hg : M.func? s = some g) (hg' : M'.func? s = some g') : g'.results = g.results := by
  rcases h s with hs | ⟨g₁, g₁', hg₁, hg₁', hP⟩
  · rw [hs, hg] at hg'
    cases hg'
    rfl
  · rw [hg₁] at hg
    rw [hg₁'] at hg'
    cases hg
    cases hg'
    exact hp _ _ hP

omit [DialectSignature d] in
omit [TyDenote d.Ty] in
/-- The target module can tail-call each symbol that the source can, when
each symbol names the same function in both, or functions in both whose
parameter types, result types and result attributes agree. -/
theorem Module.tailCallable_of_calls {M M' : Module d} {P : Func d → Func d → Prop}
    (h : ∀ s, M'.func? s = M.func? s ∨
      ∃ g g', M.func? s = some g ∧ M'.func? s = some g' ∧ P g g')
    (hp : ∀ g g', P g g' → g'.params.map (·.2) = g.params.map (·.2) ∧
      g'.results = g.results ∧ g'.resultAttrs = g.resultAttrs)
    (ts rs : List d.Ty) (as : List (List Attr)) (s : Name) (hs : M.tailCallable ts rs as s = true) :
    M'.tailCallable ts rs as s = true := by
  unfold Module.tailCallable at hs ⊢
  rcases h s with he | ⟨g, g', hg, hg', hP⟩
  · rw [he]
    exact hs
  · rw [hg] at hs
    rw [hg']
    obtain ⟨hpp, hpr, hpa⟩ := hp _ _ hP
    have hall : g'.resultAttrsAll = g.resultAttrsAll := by
      simp only [Func.resultAttrsAll, hpr, hpa]
    simp only [Bool.and_eq_true, beq_iff_eq] at hs ⊢
    rw [hall, hpr]
    exact ⟨⟨hpp.trans hs.1.1, hs.1.2⟩, hs.2⟩

/-- The environment that binds each parameter of `f` to its argument. -/
abbrev Func.bindParams (f : Func d) (args : List (DVal d)) : Env d :=
  (f.params.map (·.1)).zip args

/-- Where a run of the function `f` on the arguments `args` starts: the ops
of its entry block, in an environment that binds each parameter to its
argument. -/
def Func.enter (f : Func d) (args : List (DVal d)) :
    Except Stuck (List (Operation d) × Env d) := do
  let some entry := f.blocks.head? | stuck "the function has no blocks"
  if !entry.params.isEmpty then stuck s!"the entry block ^{entry.label} declares arguments"
  if args.map (·.1) = f.params.map (·.2) then pure (entry.body, f.bindParams args)
  else stuck s!"a call passes @{f.name} arguments of types other than its parameter types"

omit [DialectSignature d] [DialectCall d] in
/-- A run of `f` that starts binds each parameter to its argument. -/
theorem Func.enter_env {f : Func d} {args : List (DVal d)} {p : List (Operation d) × Env d}
    (h : f.enter args = .ok p) : p.2 = f.bindParams args := by
  simp only [Func.enter] at h
  split at h
  · split at h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · cases h
        rfl
      · cases h
  · cases h

end Koan
