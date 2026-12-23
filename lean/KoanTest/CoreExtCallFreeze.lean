import KoanTest.CoreExtCallRule

/-!
A caller freezes a poison flag before dispatching to a function that sends
one of two pointers to the world. The target's flag is one. The caller's
entry guard can choose one on the source, although zero is also possible
there and would send a different allocation to the same declaration.
-/

namespace KoanTest.CoreExtCallFreeze

open Koan Koan.Core Koan.Memory KoanTest.CoreExtCallRule

private abbrev A := DialectTrace.Acts CoreDialect
private abbrev S := TraceState Nat w
private abbrev lay : Nat → MemLayout := fun _ => MemLayout.default
local instance : DialectRun CoreDialect (TraceM (Step A) S) :=
  DialectTrace.stepAt (d := CoreDialect) lay id RunItems.empty
private abbrev agree := ExtAgree.escaped (d := CoreDialect) (w := w) id

private def params : List (Name × Ty) := [("flag", .int 1), ("p", .ptr 0), ("q", .ptr 0)]
private def freeze := op [("b", .int 1)] (.freeze 1) ["flag"]
private def invoke := op [] (.call "dispatch" (params.map (·.2)) [] []) ["b", "p", "q"]
private def ret := op [] (.ret []) []
private def caller : Func CoreDialect :=
  { name := "caller", params, results := [], body := { blocks :=
      [{ label := "entry", params := [], body := [freeze, invoke, ret] }] } }

private def branch := op [] .condBr ["flag"] (succs := [⟨"send", ["p"]⟩, ⟨"send", ["q"]⟩])
private def ext := op [] (.call "g" [.ptr 0] [] []) ["root"]
private def send : Block CoreDialect := { label := "send", params := [("root", .ptr 0)], body := [ext, ret] }
private def dispatch : Func CoreDialect :=
  { name := "dispatch", params, results := [], body := { blocks :=
      [{ label := "entry", params := [], body := [branch] }, send] } }
private def M : Module CoreDialect :=
  { items := [.func caller, .func dispatch, .extern { name := "g", params := send.params, results := [] }], locs := [] }

/-- No function of the module marks a copy. -/
private theorem copies : ∀ g ∈ M.funcs, copyFree g = true := by decide

/-- A function with no marker of a copy does the default at its places. -/
private theorem dflt {g : Func CoreDialect} (h : copyFree g = true) :
    g.HooksDefaultAt (TraceM (Step A) S) :=
  defaultAt lay h

/-- Core calls enter their callees in one way. -/
private theorem once : EntersOnce (Step A) Nat w CoreDialect := Core.entersOnce lay id RunItems.empty

private def vs (x : PoisonOr (BitVec 1)) : List (DVal CoreDialect) :=
  [⟨.int 1, x⟩, ⟨.ptr 0, .value ⟨some 0, 0⟩⟩, ⟨.ptr 0, .value ⟨some 1, 0⟩⟩]
private def env (x : PoisonOr (BitVec 1)) : Env CoreDialect := (params.map (·.1)).zip (vs x)
private def start (x : PoisonOr (BitVec 1)) (s : S) : TCfg CoreDialect Nat w :=
  ⟨caller, env x, [freeze, invoke, ret], s⟩
private def after (x : PoisonOr (BitVec 1)) (r : HVector toType (returnTypes freeze.op)) (s : S) :
    TCfg CoreDialect Nat w :=
  ⟨caller, (freeze.results.map (·.1)).zip r.toDVals ++ env x, [invoke, ret], s⟩
private def single (x : PoisonOr (BitVec 1)) : HVector toType (sig freeze.op) := .cons x .nil

/-- Characterize a successful freeze in the installed, marked semantics. -/
private theorem freeze_iff (x : PoisonOr (BitVec 1)) (s : S) (rs : HVector toType (returnTypes freeze.op))
    (t : List (Step A)) (u : S) :
    DialectDenote.denote (d := CoreDialect) (m := TraceM (Step A) S) freeze.op (single x) s (.ok (rs, t, u)) ↔
      ∃ b, rs = .cons (.value b) .nil ∧ t = [.tick] ∧ u = s ∧ (x = .poison ∨ x = .value b) := by
  letI : DialectDenote CoreDialect (StateT (Memories Nat w) SetM) :=
    DialectMemDenote.denoteAt (d := CoreDialect) lay id RunItems.empty
  constructor
  · intro step
    rcases (TraceM.bind_apply _ _ _ _).1 step with ⟨v₀, _, _, e, htick, ⟨_, hm, rfl⟩, he⟩ | ⟨_, _, h, _⟩
    · cases htick
      rcases hm with ⟨v, m, hv, rfl⟩ | ⟨_, _, rfl⟩
      · erw [(Op.liftsSetM (.freeze 1) rfl rfl lay id RunItems.empty (single x)).1] at hv
        rcases (SetM.lift_apply _ _ _).1 hv with ⟨a, ha, heq⟩ | ⟨_, _, h⟩
        · cases heq
          obtain ⟨b, hb, hx⟩ := (freeze_denote _ _ _).1 ha
          cases hb
          cases he
          exact ⟨b, rfl, rfl, rfl, hx⟩
        · cases h
      · cases he
    · cases h
  · rintro ⟨b, rfl, rfl, hu, hx⟩
    subst u
    let r : HVector toType (returnTypes freeze.op) := .cons (.value b) .nil
    have mem : DialectDenote.denote (d := CoreDialect)
        (m := StateT (Memories Nat w) SetM) freeze.op (single x) s.mem (.ok (r, s.mem)) := by
      erw [(Op.liftsSetM (.freeze 1) rfl rfl lay id RunItems.empty (single x)).1]
      exact (SetM.lift_apply _ _ _).2 (.inl ⟨_, (freeze_denote _ _ _).2 ⟨b, rfl, hx⟩, rfl⟩)
    exact (TraceM.bind_apply _ _ _ _).2 (.inl ⟨(), [.tick], s, _, rfl,
      ⟨_, .inl ⟨r, s.mem, mem, rfl⟩, rfl⟩, rfl⟩)

private theorem cannotCall {o : Operation CoreDialect} {args : HVector toType (sig o.op)}
    {s u : S} {n n' sym ts av tr} (h : Func.TCallsAt M o args s n sym ts av n' (tr : List (Step A)) u)
    (none : callee? o.op = Option.none) : False := by
  cases h with
  | fixed h => rw [none] at h; contradiction
  | picked h => rw [none] at h; contradiction

private def one : HVector toType (returnTypes freeze.op) := .cons (.value 1) .nil

private theorem target_next {d d₁ : TCfg CoreDialect Nat w} {s : S} {t F}
    (step : TCfg.Next A M d d₁ t F) (initial : d = start (.value 1) s) :
    d₁ = after (.value 1) one s ∧ t = [.tick] := by
  cases step with
  | denote _ ha _ _ hx _ =>
    cases initial
    have argsEq : (env (.value 1)).operands (sig freeze.op) freeze.operands = .ok (single (.value 1)) := rfl
    rw [argsEq] at ha
    cases ha
    obtain ⟨b, rfl, rfl, rfl, h | h⟩ := (freeze_iff _ _ _ _ _).1 hx <;> cases h
    exact ⟨rfl, rfl⟩
  | goto _ _ _ empty _ _ => cases initial; cases empty
  | ext _ _ _ hc _ _ _ _ _ | ret _ _ _ hc _ _ _ _ _ => cases initial; exact (cannotCall hc rfl).elim

private theorem source_next (s : S) (b : BitVec 1) : TCfg.Next A M (start .poison s)
    (after .poison (.cons (.value b) .nil) s) [.tick] 1 :=
  .denote (o := freeze) (args := single .poison) rfl rfl rfl rfl
    ((freeze_iff _ _ _ _ _).2 ⟨b, rfl, rfl, rfl, .inl rfl⟩) rfl

private theorem call_next {d d₁ : TCfg CoreDialect Nat w} {t F}
    (step : TCfg.Next A M d d₁ t F) (hos : d.os = [invoke, ret]) : d₁.os = [ret] := by
  cases step <;> cases hos <;> first | rfl | contradiction

private theorem ret_last {d d₁ : TCfg CoreDialect Nat w} {t F}
    (step : TCfg.Next A M d d₁ t F) (hos : d.os = [ret]) : False := by
  cases step with
  | goto _ _ _ _ _ jump => cases hos; simp [ret, op, Func.jump, stuck] at jump
  | _ => cases hos; contradiction

private def G (c d : TCfg CoreDialect Nat w) : Prop :=
  c = d ∨ (∃ s, c = start .poison s ∧ d = start (.value 1) s) ∨
    (∃ s, c = after .poison one s ∧ d = after (.value 1) one s) ∨ d.os = [ret]

private def args : HVector toType (sig invoke.op) :=
  .cons (.value 1) (.cons (.value ⟨some 0, 0⟩) (.cons (.value ⟨some 1, 0⟩) .nil))

private theorem fixed_invoke {av : HVector toType (sig invoke.op)} {s u : S} {n n' sym}
    {ts : List CoreDialect.Ty} {ca : HVector toType ts} {tr : List (Step A)}
    (call : Func.TCallsAt M invoke av s n sym ts ca n' tr u) : sym = "dispatch" := by
  cases call with
  | fixed h => change some (Callee.fixed "dispatch") = some (Callee.fixed sym) at h; cases h; rfl
  | picked h => cases h

private theorem guard : TCfg.Guard A agree M M G := by
  have eqGuard : TCfg.Guard A (TraceAgree.calls agree) M M (fun (c d : TCfg CoreDialect Nat w) => c = d) :=
    TCfg.Guard.eq (A := A) once (agree := TraceAgree.calls agree)
      (fun _ _ => rfl) Ty.isRefinedBy_refl
      (Act.isRefinedBy_refl Event.isRefinedBy_refl) (fun _ _ _ => trivial)
  constructor
  · intros; trivial
  · intro c d d₁ t F hg step matched
    rcases hg with same | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | last
    · obtain ⟨_, _, _, move, hm, ht, eq⟩ := eqGuard.next same step matched
      exact ⟨_, _, _, move, hm, ht, .inl eq⟩
    · obtain ⟨rfl, rfl⟩ := target_next step rfl
      refine ⟨_, _, _, source_next s 1, ⟨rfl, rfl, ?_, TraceState.isRefinedBy_refl _⟩, trivial,
        .inr (.inr (.inl ⟨s, rfl, rfl⟩))⟩
      exact ⟨rfl, ⟨rfl, rfl⟩, rfl, ⟨rfl, trivial⟩, Env.isRefinedBy_refl Ty.isRefinedBy_refl _⟩
    · obtain ⟨_, _, _, move, hm, ht⟩ := matched
      exact ⟨_, _, _, move, hm, ht, .inr (.inr (.inr (call_next step rfl)))⟩
    · exact (ret_last step last).elim
  · intro c d o os av bv n n' sym ts ca tr s₁ g g' body genv hg hos hos' ha hb hr ht ct hs hs' hen source
    rcases hg with same | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | last
    · obtain ⟨_, _, _, cs, hv, htr, hu, inside, box⟩ :=
        eqGuard.enter same hos hos' ha hb hr ht ct hs hs' hen source
      exact ⟨_, _, _, cs, hv, htr, hu, fun eq t s₂ e t' s₂' e' hE hE' he hs =>
        .inl (inside eq t s₂ e t' s₂' e' hE hE' he hs), box⟩
    · cases hos'; exact (cannotCall ct rfl).elim
    · cases hos'
      have h₀ : (after .poison one s).env.operands (sig invoke.op) invoke.operands = .ok args := rfl
      have h₁ : (after (.value 1) one s).env.operands (sig invoke.op) invoke.operands = .ok args := rfl
      rw [h₀] at ha
      rw [h₁] at hb
      cases ha
      cases hb
      refine ⟨ca, tr, s₁, ct, HVector.forall₂_refl (fun v => Ty.isRefinedBy_refl v) _,
        Step.list_isRefinedBy_refl (Act.isRefinedBy_refl Event.isRefinedBy_refl) _,
        TraceState.isRefinedBy_refl _, ?_, fun _ => trivial⟩
      intro _ t s₂ e t' s₂' e' hE hE' _ _
      obtain ⟨rfl, rfl, rfl⟩ := hE.eq_default (dflt (copies _ (List.mem_of_find?_eq_some hs')))
      obtain ⟨rfl, rfl, rfl⟩ := hE'.eq_default (dflt (copies _ (List.mem_of_find?_eq_some hs')))
      exact .inl rfl
    · rw [last] at hos'; cases hos'; cases ht
  · intro c d o os av bv n n' sym ts ca tr s₁ g g' body genv hg hos hos' ha hb hr ht ct hs hs' hen source
    rcases hg with same | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | last
    · obtain ⟨_, _, _, cs, hv, htr, hu, inside, box⟩ :=
        eqGuard.tail same hos hos' ha hb hr ht ct hs hs' hen source
      exact ⟨_, _, _, cs, hv, htr, hu, fun eq t s₂ e t' s₂' e' hE hE' he hs =>
        .inl (inside eq t s₂ e t' s₂' e' hE hE' he hs), box⟩
    · cases hos'; cases ht
    · cases hos'; cases ht
    · rw [last] at hos'; cases hos'
      cases ct with
      | fixed h => cases h
      | picked h _ => cases h
  · intro c d o os av bv n n' sym ts ca tr s₁ hg hos hos' ha hb hr ht ct hs hd source
    rcases hg with same | ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩ | last
    · exact eqGuard.ext same hos hos' ha hb hr ht ct hs hd source
    · cases hos'; exact (cannotCall ct rfl).elim
    · cases hos'; rw [fixed_invoke ct] at hs; cases hs
    · rw [last] at hos'; cases hos'; cases ht

/-- The selected source step reaches the same dispatch arguments as the target.
The guard follows the called function to its external declaration. -/
private theorem guarded_entry (s : S) : caller.GuardedEntry A agree M M (vs .poison) s (vs (.value 1)) s := by
  refine ⟨G, guard, ?_⟩
  intro body e t s₁ e₁ t' s₁' e₁' h hE hE' _ _
  obtain ⟨rfl, rfl, rfl⟩ := hE.eq_default (dflt (by decide))
  obtain ⟨rfl, rfl, rfl⟩ := hE'.eq_default (dflt (by decide))
  cases h
  exact .inr (.inl ⟨_, rfl, rfl⟩)

private abbrev bit (b : Bool) : BitVec 1 := if b then 1 else 0
private abbrev index (b : Bool) : Nat := if b then 0 else 1
private def datum (b : Bool) : HVector toType (sig ext.op) := .cons (.value ⟨some (index b), 0⟩) .nil
private def entered (s : S) : S := { s with mem := s.mem.enter }
private def callee (b : Bool) (s : S) : TCfg CoreDialect Nat w :=
  ⟨dispatch, env (.value (bit b)), [branch], entered s⟩
private def called (b : Bool) (s : S) : TCfg CoreDialect Nat w :=
  ⟨dispatch, ["root"].zip (datum b).toDVals ++ env (.value (bit b)), [ext, ret], entered s⟩

/-- Both choices really do reach the same declaration in this caller. The
conditional branch binds its pointer operand from a different predecessor
argument on each choice. -/
private theorem source_path (b : Bool) (s : S) :
    let r : HVector toType (returnTypes freeze.op) := .cons (.value (bit b)) .nil
    TCfg.Next A M (start .poison s) (after .poison r s) [.tick] 1 ∧
    TCfg.Move A M (after .poison r s) (callee b s) [] 1 ∧
    TCfg.Next A M (callee b s) (called b s) [.tick] 1 ∧
    (called b s).env.operands (sig ext.op) ext.operands = .ok (datum b) := by
  refine ⟨source_next _ _, ?_, ?_, by cases b <;> rfl⟩
  · let av : HVector toType (sig invoke.op) := .cons (.value (bit b))
      (.cons (.value ⟨some 0, 0⟩) (.cons (.value ⟨some 1, 0⟩) .nil))
    exact .enter (o := invoke) (args := av) (sym := "dispatch") rfl rfl rfl (.fixed rfl) rfl rfl
      (Func.TEnters.default (dflt (by decide)))
  · refine .goto (o := branch) (args := single (.value (bit b))) (b := send) (i := index b)
      rfl rfl rfl rfl ?_ (by cases b <;> rfl) rfl
    exact (TraceM.bind_apply _ _ _ _).2 (.inl ⟨(), [.tick], entered s, _, rfl,
      ⟨_, .inl ⟨Exit.goto (index b), (entered s).mem, by cases b <;> rfl, rfl⟩, rfl⟩, rfl⟩)

private def bothLive := st [blk [.bits 7], blk [.bits 8]] []

/-- A guard exists even though one source choice exposes allocation 1
instead of the target's allocation 0. Both are live in the entered frames. -/
example :
    vs .poison ⊑ vs (.value 1) ∧
    caller.GuardedEntry A agree M M (vs .poison) bothLive (vs (.value 1)) bothLive ∧
    ¬ agree (datum false).toDVals (called false (entered bothLive)).s
        (datum true).toDVals (called true (entered bothLive)).s := by
  refine ⟨⟨⟨rfl, trivial⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩, guarded_entry _, ?_⟩
  intro h
  unfold agree ExtAgree.escaped TraceState.escapeCall at h
  rw [TraceState.reach, dite_eq_left (by decide), TraceState.reach, dite_eq_right (by decide),
    TraceState.reach, dite_eq_left (by decide), TraceState.reach, dite_eq_right (by decide)] at h
  cases h

end KoanTest.CoreExtCallFreeze
