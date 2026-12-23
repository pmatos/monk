import KoanTest.CoreExtCallRule

/-!
The post-return cut of #51 Q5. The old callee returns the poison argument
and its replacement returns the live pointer. Both are called with the same
two values. The caller passes the returned pointer to a declaration.
-/

namespace KoanTest.CoreExtCallReturn

open Koan Koan.Core Koan.Memory KoanTest.CoreExtCallRule

private abbrev A := DialectTrace.Acts CoreDialect
private abbrev S := TraceState Nat w
private abbrev lay : Nat → MemLayout := fun _ => MemLayout.default
local instance : DialectRun CoreDialect (TraceM (Step A) S) :=
  DialectTrace.stepAt (d := CoreDialect) lay id RunItems.empty

/-- A function with no marker of a copy does the default at its places. -/
private theorem dflt {g : Func CoreDialect} (h : copyFree g = true) :
    g.HooksDefaultAt (TraceM (Step A) S) :=
  defaultAt lay h

private abbrev P := Ty.ptr 0
private abbrev args : HVector (toType (Ty := Ty)) [P, P] :=
  .cons .poison (.cons (.value ⟨some 0, 0⟩) .nil)
private def params := [("absent", P), ("live", P)]
private abbrev env : Env CoreDialect := ["absent", "live"].zip args.toDVals
private def pick (result : Name) : Func CoreDialect :=
  { name := "pick", params, results := [P],
    body := { blocks := [{ label := "entry", params := [], body := [op [] (.ret [P]) [result]] }] } }
private def call := op [("p", P)] (.call "pick" [P, P] [P] []) ["absent", "live"]
private def ext := op [] (.call "outside" [P] [] []) ["p"]
private def rest := [ext, op [] (.ret []) []]
private def caller : Func CoreDialect :=
  { name := "caller", params, results := [], body := { blocks :=
    [{ label := "entry", params := [], body := call :: rest }] } }
private def mod (result : Name) : Module CoreDialect :=
  { items := [.func caller, .func (pick result), .extern { name := "outside", params := [("x", P)], results := [] }], locs := [] }

example : (mod "absent").replaceBody "pick" (pick "live").body = mod "live" := rfl

private def start : TCfg CoreDialect Nat w := ⟨caller, env, call :: rest, q4⟩
private def resumed (p : ⟦P⟧) : TCfg CoreDialect Nat w := ⟨caller, ("p", ⟨P, p⟩) :: env, rest, q4⟩

private theorem resumes {name : Name} (p : ⟦P⟧)
    (read : env.operands [P] [name] = .ok (.cons p .nil)) :
    TCfg.Next A (mod name) start (resumed p) [.tick] 2 := by
  let ret := op [] (.ret [P]) [name]
  let s := { q4 with mem := q4.mem.enter }
  have hx : DialectDenote.exit (d := CoreDialect) (m := TraceM (Step A) S) ret.op (.cons p .nil) s
      (.ok (.ret, [.tick], s)) :=
    (TraceM.bind_apply _ _ _ _).2 (.inl ⟨(), [.tick], s, _, rfl,
      ⟨_, .inl ⟨Exit.ret, s.mem, rfl, rfl⟩, rfl⟩, rfl⟩)
  have run : Func.traceOps (Step A) (mod name) 1 (pick name) env [ret] s
      (.ok (.ok (.ret ([⟨P, p⟩], 0)), [.tick], s)) :=
    (Func.tStepPath_iff (TraceEnd.notStuck_ok _ _ _)).2
      (.ret (o := ret) (args := .cons p .nil) rfl read rfl rfl hx rfl rfl)
  have framed : Func.traceCall (Step A) (mod name) 1 (pick name) args.toDVals [ret] q4
      (.ok (.ok (.ret ([⟨P, p⟩], 0)), [.tick], q4)) :=
    (Func.traceCall_iff_default (dflt (by rfl)) (genv := env) rfl).2 ⟨_, run, rfl⟩
  exact .ret (o := call) (args := args) rfl rfl rfl (.fixed rfl) rfl rfl framed rfl rfl

private abbrev live : ⟦P⟧ := .value ⟨some 0, 0⟩
private abbrev agree := ExtAgree.escaped (d := CoreDialect) (w := w) id

private theorem fixed_args {M : Module CoreDialect} {a : HVector (toType (Ty := Ty)) [P]} {s u : S}
    {n k : Nat} {sym : Name} {ts : List CoreDialect.Ty} {av : HVector toType ts} {tr : List (Step A)}
    (call : Func.TCallsAt M ext a s n sym ts av k tr u) : av.toDVals = a.toDVals ∧ u = s := by
  cases call with
  | fixed _ => exact ⟨rfl, rfl⟩
  | picked h => cases h

/-- After the two actual callee returns, the caller's guard must compare
the selected returned values at the declaration it is about to call. -/
private theorem after_return {G : TCfg CoreDialect Nat w → _ → Prop} {entry : Func CoreDialect → CallInputRel CoreDialect S}
    (guard : TCfg.Guard A agree (mod "absent") (mod "live") G entry) :
    TCfg.Next A (mod "absent") start (resumed .poison) [.tick] 2 ∧
    TCfg.Next A (mod "live") start (resumed live) [.tick] 2 ∧
    ¬ G (resumed .poison) (resumed live) := by
  refine ⟨resumes _ rfl, resumes _ rfl, ?_⟩
  intro h
  let a : HVector (toType (Ty := Ty)) [P] := .cons .poison .nil
  let b : HVector (toType (Ty := Ty)) [P] := .cons live .nil
  have ct : Func.TCallsAt (mod "live") ext b q4 0 "outside" [P] b 0 ([] : List (Step A)) q4 := .fixed rfl
  have cs : Func.TCallsAt (mod "absent") ext a q4 0 "outside" [P] a 0 ([] : List (Step A)) q4 := .fixed rfl
  obtain ⟨av, tr, s, matched, _, _, _, ag⟩ := guard.ext (o := ext) (args := a) (args' := b) h rfl rfl rfl rfl
    rfl rfl ct rfl rfl ⟨a, [], q4, cs, ⟨trivial, trivial⟩, trivial, TraceState.isRefinedBy_refl _⟩
  obtain ⟨eqv, rfl⟩ := fixed_args matched
  rw [eqv] at ag
  change agree _ _ _ _ at ag
  unfold agree ExtAgree.escaped TraceState.escapeCall at ag
  rw [TraceState.reach, dite_eq_right (by decide), TraceState.reach, dite_eq_left (by decide),
    TraceState.reach, dite_eq_right (by decide)] at ag
  cases ag

private abbrev oldRet := op [] (.ret [P]) ["absent"]
private abbrev inner : S := { q4 with mem := q4.mem.enter }
private abbrev oldResult : List (DVal CoreDialect) := [⟨P, .poison⟩]

private theorem old_path {e n} (path : Func.TStepPath (mod "absent") n (pick "absent") env oldRet [] inner e)
    {vs k t u} (ends : e = .ok (.ok (.ret (vs, k)), (t : List (Step A)), u)) :
    vs = oldResult ∧ u = inner := by
  cases path with
  | ret _ ha _ _ hx _ =>
    rw [show env.operands (sig oldRet.op) oldRet.operands = .ok (.cons .poison .nil) from rfl] at ha
    cases ha
    cases ends
    refine ⟨rfl, ?_⟩
    rcases (TraceM.bind_apply _ _ _ _).1 hx with ⟨_, _, _, _, tick, ⟨_, hm, rfl⟩, he⟩ | ⟨_, _, h, _⟩
    · cases tick
      rcases hm with ⟨_, _, hv, rfl⟩ | ⟨_, _, rfl⟩
      · cases (hv : _ = _)
        cases he
        rfl
      · cases he
    · cases h
  | goto _ _ _ _ _ jump _ => simp [oldRet, op, Func.jump, stuck] at jump
  | exitUB => cases ends
  | _ => contradiction

private theorem old_returns {U k vs t u}
    (h : Func.traceCall (Step A) (mod "absent") U (pick "absent") args.toDVals [oldRet] q4
      (.ok (.ok (.ret (vs, k)), t, u))) : vs = oldResult ∧ u = q4 := by
  obtain ⟨e, run, ends⟩ := (Func.traceCall_iff_default (dflt (by rfl)) (genv := env) rfl).1 h
  cases e with
  | error => cases ends
  | ok x =>
    obtain ⟨v, t, s⟩ := x
    cases ends
    cases U with
    | zero => cases Func.traceOps_zero.1 run
    | succ n =>
      obtain ⟨eqv, rfl⟩ := old_path ((Func.tStepPath_iff (TraceEnd.notStuck_ok _ _ _)).1 run) rfl
      exact ⟨eqv, rfl⟩

private theorem old_next {c d : TCfg CoreDialect Nat w} {t F}
    (h : TCfg.Next A (mod "absent") c d t F) (initial : c = start) : d = resumed .poison := by
  cases h with
  | denote _ _ _ hc _ _ => cases initial; cases hc
  | goto _ _ _ empty _ _ => cases initial; cases empty
  | ext _ _ _ hc missing _ _ _ _ =>
    cases initial
    cases hc with
    | fixed sym => cases sym; cases missing
    | picked sym => cases sym
  | ret _ ha _ hc lookup enter ran _ _ =>
    cases initial
    rw [show env.operands (sig call.op) call.operands = .ok args from rfl] at ha
    cases ha
    cases hc with
    | picked sym => cases sym
    | fixed sym =>
      cases sym
      cases lookup
      cases enter
      obtain ⟨rfl, rfl⟩ := old_returns ran
      rfl

/-- No guard contains the common starting configurations. The source's only
return supplies poison, so selecting its move cannot repair the mismatch at
the caller's next declaration. -/
example {G : TCfg CoreDialect Nat w → _ → Prop} {entry : Func CoreDialect → CallInputRel CoreDialect S}
    (guard : TCfg.Guard A agree (mod "absent") (mod "live") G entry) : ¬ G start start := by
  intro initial
  obtain ⟨old, new, excluded⟩ := after_return guard
  have matched : (resumed .poison).Matched (resumed live) :=
    ⟨rfl, rfl, ⟨rfl, ⟨rfl, trivial⟩, Env.isRefinedBy_refl Ty.isRefinedBy_refl _⟩, TraceState.isRefinedBy_refl _⟩
  obtain ⟨_, _, _, source, _, _, inside⟩ := guard.next initial new ⟨_, _, _, old, matched, trivial⟩
  exact excluded (old_next source rfl ▸ inside)

end KoanTest.CoreExtCallReturn
