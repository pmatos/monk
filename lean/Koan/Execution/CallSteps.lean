import Koan.Execution.Jumps

/-!
# The steps of a call

A call is the one step of a run that the section on progress with jumps
and loops does not take. The section after this one proves that it is never
stuck and always has a way to go on, for a call in a valid function whose
module names its callee. It rests on these facts:

* _A sequence has a path when its parts have one._ A path of a callee's
  run that ends with UB or stuck ends its caller's run so, so a caller's
  run has a path whenever its callee's has one and the caller has one
  after each return of the callee.
* _The callee is found._ When the module's symbol table gives a symbol a
  type, the module has a function of that symbol and that type, which the
  run finds by the same search, and it is a function of the module. A tail
  call of that type can reach it too.
* _A function returns values of its result types._ The interpreter checks
  the types of the values that a function returns before it returns them,
  so every return of a run of a function's ops returns values of the
  function's result types, whatever its ops do. A call whose types are its
  callee's then receives values of its own result types.
* _The callee starts._ A run of a function on values of its parameter
  types starts at its entry block, with its parameters bound to them, when
  its entry block declares no arguments.
* _At the start of a function, binding its parameters holds every value in
  scope._ Only the parameters are in scope at the entry block's first op,
  so the run's environment holds every value in scope there.
* _An op's results join the scope._ After an op binds its results to
  values of their types, the environment holds every value in scope at the
  next op, as the section on scope along a run proves of an op that is not
  a call.
-/

namespace Koan

open SetM

/-- `x >>= g` has a path when `x` has one, and `g` has one on each result
of `x`. -/
theorem HasPath.bind {α β : Type} {x : ExceptT Stuck SetM α} {g : α → ExceptT Stuck SetM β}
    (hx : HasPath x) (hg : ∀ a, x.run (.ok (.ok a)) → HasPath (g a)) : HasPath (x >>= g) := by
  obtain ⟨e, he⟩ := hx
  match e, he with
  | .ok (.ok a), he => exact HasPath.bind_ok he (hg a he)
  | .ok (.error st), he => exact ⟨_, (run_bind x g _).2 (.inr (.inl ⟨st, he, rfl⟩))⟩
  | .ub r, he => exact ⟨_, (run_bind x g _).2 (.inr (.inr ⟨r, he, rfl⟩))⟩

section

variable {d : Dialect}

/-- The module's symbol table gives a symbol a type only when the module
has a function of that symbol and that type, which the run finds. -/
theorem Module.func?_of_symbols {M : Module d} {s : Name} {ft : FuncType d}
    (h : M.symbols s = some ft) :
    ∃ g, M.func? s = some g ∧ g ∈ M.funcs ∧ g.params.map (·.2) = ft.params ∧
      g.results = ft.results := by
  obtain ⟨g, hg, hty⟩ := Option.map_eq_some_iff.1 h
  subst hty
  exact ⟨g, hg, List.mem_of_find?_eq_some hg, rfl, rfl⟩

/-- The op validator and evaluator resolve a fixed callee in the same table:
a matching definition, or a declaration accepting the call when it has no definition. -/
theorem Module.callable_iff_valid [DecidableEq d.Ty] (M : Module d) (s : Name)
    (ts rs : List d.Ty) :
    M.callable ts rs s = true ↔ M.symbols s = some ⟨ts, rs⟩ ∨
      M.table.declarations s (acceptsCall (d := d) ts rs) = true := by
  unfold Module.callable SymbolTable.declarations
  change _ ↔ (M.func? s).map Func.type = _ ∨ (!(M.func? s).isSome && _) = true
  cases h : M.func? s with
  | none =>
    simp [Module.declares, SymbolTable.externs, Module.table, Extern.accepts]
    constructor <;> rintro ⟨i, hi, he⟩ <;> refine ⟨i, hi, ?_⟩ <;>
      cases hx : i.extern? <;> simp_all
  | some g => simp [Func.type]

/-- A declaration that accepts a call by two tests accepts it by the first. -/
theorem SymbolTable.declarations_of_and {t : SymbolTable d} {s : Name}
    {p q : List d.Ty → List d.Ty → Bool → Bool}
    (h : t.declarations s (fun ps qs v => p ps qs v && q ps qs v) = true) :
    t.declarations s p = true := by
  unfold SymbolTable.declarations at *
  simp only [Bool.and_eq_true, List.any_eq_true] at *
  obtain ⟨h₁, e, he, hn, hp, -⟩ := h
  exact ⟨h₁, e, he, hn, hp⟩

/-- A symbol that the table gives a function's type is a function of the
module that a tail call of that type can reach. -/
theorem Module.tailTyped_of_symbols [DecidableEq d.Ty] {M : Module d} {s : Name}
    {ts rs : List d.Ty} (h : M.symbols s = some ⟨ts, rs⟩) : M.tailTyped ts rs s = true := by
  obtain ⟨g, hg, -, hp, hr⟩ := Module.func?_of_symbols h
  simp [Module.tailTyped, hg, hp, hr]

variable [TyDenote d.Ty]

/-- Every return of `s` returns values of the types `ts`. -/
def ReturnsTypes (ts : List d.Ty) (s : ExceptT Stuck SetM (Result (List (DVal d) × Nat))) :
    Prop :=
  ∀ vs k, s.run (.ok (.ok (.ret (vs, k)))) → vs.map (·.1) = ts

namespace ReturnsTypes

variable {ts : List d.Ty}

/-- `x >>= g` returns values of the types `ts` when `g` does on each
result of `x`. -/
theorem bind {β : Type} {x : ExceptT Stuck SetM β}
    {g : β → ExceptT Stuck SetM (Result (List (DVal d) × Nat))}
    (h : ∀ b, x.run (.ok (.ok b)) → ReturnsTypes ts (g b)) : ReturnsTypes ts (x >>= g) := by
  intro vs k hk
  rcases (run_bind x g _).1 hk with ⟨b, hb, hg⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩
  · exact h b hb vs k hg
  · cases he
  · cases he

/-- A stuck computation returns nothing. -/
theorem of_stuck {r : String} :
    ReturnsTypes ts (liftExcept (stuck r) : ExceptT Stuck SetM (Result (List (DVal d) × Nat))) :=
  fun _ _ hk => nomatch (run_liftExcept _ _).1 hk

/-- A run that runs out of fuel returns nothing. -/
theorem exhausted :
    ReturnsTypes ts (pure .fuelExhausted : ExceptT Stuck SetM (Result (List (DVal d) × Nat))) :=
  fun _ _ hk => nomatch (run_pure _ _).1 hk

/-- A computation that returns values of the types `ts` returns values of
types equal to them. -/
theorem of_eq {ts' : List d.Ty}
    {x : ExceptT Stuck SetM (Result (List (DVal d) × Nat))} (h : ts = ts')
    (hx : ReturnsTypes ts x) : ReturnsTypes ts' x :=
  h ▸ hx

/-- A return of values of the types `ts`. -/
theorem ret {vs : List (DVal d)} {k : Nat} (h : vs.map (·.1) = ts) :
    ReturnsTypes ts (pure (.ret (vs, k)) : ExceptT Stuck SetM (Result (List (DVal d) × Nat))) :=
  fun _ _ hk => by cases (run_pure _ _).1 hk; exact h

variable [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d SetM] in
/-- What a call does once its callee is entered returns values of the types
that its callee's body returns. -/
theorem callBody {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} (h : ∀ env, ReturnsTypes ts (run g env body)) :
    ReturnsTypes ts (Func.callBody run g args body) := by
  rw [Func.callBody_setM]
  refine bind fun _ _ => bind fun _ _ => bind fun r hr => ?_
  match r, hr with
  | .fuelExhausted, _ => exact exhausted
  | .ret (vs, _), hr =>
    refine bind fun ws hws => ret ?_
    rcases (run_lift _ _).1 hws with ⟨_, hw, he⟩ | ⟨_, _, he⟩
    · cases he
      exact (leaveResults_types _ _ _ hw).trans (h _ vs _ hr)
    · cases he

variable [DecidableEq d.Ty] [DialectSignature d] [DialectDenote d SetM] in
omit [DecidableEq d.Ty] in
/-- What a tail call does returns values of the types that its callee's
body returns. -/
theorem tailBody {run : Func d → Env d → List (Operation d) →
      ExceptT Stuck SetM (Result (List (DVal d) × Nat))} {g : Func d} {args : List (DVal d)}
    {body : List (Operation d)} (h : ∀ env, ReturnsTypes ts (run g env body)) :
    ReturnsTypes ts (Func.tailBody run g args body) := by
  rw [Func.tailBody_setM]
  exact bind fun _ _ => h _

end ReturnsTypes

variable [DecidableEq d.Ty] [DialectSignature d] [DialectCall d] [DialectDenote d SetM]

/-- A run of ops of `f` returns values of `f`'s result types: the
interpreter checks them before it returns. -/
theorem Func.runOps_returns (M : Module d) (n : Nat) :
    ∀ (f : Func d) (env : Env d) (os : List (Operation d)),
      ReturnsTypes f.results (Func.runOps (m := SetM) M n f env os) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f env os
    match n, os with
    | 0, _ => simp only [Func.runOps]; exact ReturnsTypes.exhausted
    | _ + 1, [] => simp only [Func.runOps]; exact ReturnsTypes.of_stuck
    | k + 1, o :: os =>
      simp only [Func.runOps]
      all_goals repeat' (first
        | (apply ReturnsTypes.bind; intro _ _)
        | exact ReturnsTypes.of_eq (by assumption)
            (ReturnsTypes.tailBody fun env => ih _ (by omega) _ env _)
        | split
        | exact ReturnsTypes.of_stuck
        | exact ReturnsTypes.exhausted
        | exact ReturnsTypes.ret (by rw [HVector.toDVals_types]; assumption)
        | exact ih _ (by omega) _ _ _
        | exact ReturnsTypes.of_eq (by assumption) (ih _ (by omega) _ _ _))

omit [DialectSignature d] [DialectCall d] [DialectDenote d SetM] in
/-- A run of `f` starts at its entry block, with its parameters bound to
values of their types, when its entry block declares no arguments. -/
theorem Func.enter_ok {f : Func d} {e : Block d} (he : f.blocks.head? = some e)
    (hep : e.params = []) {dvs : List (DVal d)} (h : dvs.map (·.1) = f.params.map (·.2)) :
    f.enter dvs = .ok (e.body, (f.params.map (·.1)).zip dvs) := by
  simp [Func.enter, he, hep, h]
  rfl

variable [DialectValidation d] {ctx : ModuleContext d} {f : Func d} {b : Block d}

omit [DecidableEq d.Ty] [DialectCall d] [DialectDenote d SetM] in
/-- After the op at index `i` of a block binds its results to values of
their types, the environment holds every value in scope at the next op. -/
theorem Func.scoped_results (hv : f.Valid ctx) (hb : b ∈ f.blocks) {i : Nat}
    (hi : i < b.body.length) {env : Env d} (hold : env.Scoped f b.label i)
    {vs : List (DVal d)} (hty : vs.map (·.1) = b.body[i].results.map (·.2)) :
    Env.Scoped ((b.body[i].results.map (·.1)).zip vs ++ env) f b.label (i + 1) :=
  Env.scoped_bind hty
    (fun _ hp => Func.typeOf_of_mem hv.namesUnique
      (Func.mem_defs_result hb (List.getElem_mem hi) hp))
    (fun x hx hnot => hold x (Func.inScope_of_next hv hb hi hx hnot))

end

end Koan
