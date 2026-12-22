import Koan.Execution.CallPlaces
import Koan.Execution.ChoiceTree
import Koan.Memory.Frames

/-!
# The places of a call, in a loop

A call runs `resultSlots`, `enterArgs` and `leaveResults` once for each
result or argument (`Koan.Execution.CallPlaces`, #53). Each recurses once
per place, inside the bind of the one before, so the compiled spec takes
stack for each: a call of 100,000 arguments overflows `koan-ref`'s stack,
where a run takes no stack per value (pmatos/funk#405). The machine runs
them in its state monad, over the tree of choices, from memories `S`
(`placeSlots`, `placeArgs` and `placeLeaves`). Each of these is the spec's
function, run from `S`, and `@[csimp]` makes Lean compile it as a loop
(`placeSlotsLoop`, `placeArgsLoop`, `placeLeavesLoop`): while a place's
hook ends at once with a value, as every hook of the default does, the
loop goes on to the next place with an accumulator, a tail call; at a hook
that does anything else, it binds the rest as the spec does.
-/

namespace KoanRef.Machine

open Koan Memory

variable {d : Dialect} [TyDenote d.Ty] [DecidableEq d.Ty] [DialectSignature d] {ε : Type}
  {N : Type} {unit : N → Nat} [DialectDenote d (StateT (Memories N unit) (ChoiceTree ε))]

local notation "SM" => StateT (Memories N unit) (ChoiceTree ε)

/-- The slots of the results whose attributes are `as` and types `ts`,
from the memories `S`. -/
@[reducible] def placeSlots (as : List (List Attr)) (ts : List d.Ty) (S : Memories N unit) :
    ChoiceTree ε (List (Option (DVal d)) × Memories N unit) :=
  (resultSlots (m := SM) as ts).run S

/-- What a callee receives for the arguments `vs` of parameters whose
attributes are `as`, from the memories `S`. -/
@[reducible] def placeArgs (as : List (List Attr)) (vs : List (DVal d)) (S : Memories N unit) :
    ChoiceTree ε (List (DVal d) × Memories N unit) :=
  (enterArgs (m := SM) as vs).run S

/-- The results of a call for the returned values `vs`, from the memories
`S`. -/
@[reducible] def placeLeaves (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d))
    (S : Memories N unit) : ChoiceTree ε (List (DVal d) × Memories N unit) :=
  (leaveResults (m := SM) as slots vs).run S

/-- `placeSlots` after the places already run, whose slots are `acc`. -/
def slotsGo (acc : Array (Option (DVal d))) :
    List (List Attr) → List d.Ty → Memories N unit →
      ChoiceTree ε (List (Option (DVal d)) × Memories N unit)
  | as :: ass, t :: ts, S =>
    match (DialectDenote.resultSlot (m := SM) as t).run S with
    | .pure (o, S') => slotsGo (acc.push (o.map (⟨t, ·⟩))) ass ts S'
    | r => r.bind fun p => ((resultSlots (m := SM) ass ts).run p.2).bind fun q =>
        .pure (acc.toList ++ p.1.map (⟨t, ·⟩) :: q.1, q.2)
  | _, _, S => .pure (acc.toList, S)

/-- `placeArgs` after the places already run, whose arguments are `acc`. -/
def argsGo (acc : Array (DVal d)) :
    List (List Attr) → List (DVal d) → Memories N unit → ChoiceTree ε (List (DVal d) × Memories N unit)
  | as :: ass, ⟨t, x⟩ :: vs, S =>
    match (DialectDenote.enterArg (m := SM) as t x).run S with
    | .pure (y, S') => argsGo (acc.push ⟨t, y⟩) ass vs S'
    | r => r.bind fun p => ((enterArgs (m := SM) ass vs).run p.2).bind fun q =>
        .pure (acc.toList ++ ⟨t, p.1⟩ :: q.1, q.2)
  | _, vs, S => .pure (acc.toList ++ vs, S)

/-- `placeLeaves` after the places already run, whose results are `acc`. -/
def leavesGo (acc : Array (DVal d)) :
    List (List Attr) → List (Option (DVal d)) → List (DVal d) → Memories N unit →
      ChoiceTree ε (List (DVal d) × Memories N unit)
  | as :: ass, slots, ⟨t, x⟩ :: vs, S =>
    match (DialectDenote.leaveResult (m := SM) as t (slotAt t (slots.headD none)) x).run S with
    | .pure (y, S') => leavesGo (acc.push ⟨t, y⟩) ass slots.tail vs S'
    | r => r.bind fun p => ((leaveResults (m := SM) ass slots.tail vs).run p.2).bind fun q =>
        .pure (acc.toList ++ ⟨t, p.1⟩ :: q.1, q.2)
  | _, _, vs, S => .pure (acc.toList ++ vs, S)

/-- `placeSlots` as a loop. -/
def placeSlotsLoop (as : List (List Attr)) (ts : List d.Ty) (S : Memories N unit) :
    ChoiceTree ε (List (Option (DVal d)) × Memories N unit) :=
  slotsGo (d := d) #[] as ts S

/-- `placeArgs` as a loop. -/
def placeArgsLoop (as : List (List Attr)) (vs : List (DVal d)) (S : Memories N unit) :
    ChoiceTree ε (List (DVal d) × Memories N unit) :=
  argsGo #[] as vs S

/-- `placeLeaves` as a loop. -/
def placeLeavesLoop (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d))
    (S : Memories N unit) : ChoiceTree ε (List (DVal d) × Memories N unit) :=
  leavesGo #[] as slots vs S

omit [DecidableEq d.Ty] in
theorem slotsGo_eq (acc : Array (Option (DVal d))) :
    ∀ (as : List (List Attr)) (ts : List d.Ty) (S : Memories N unit),
      slotsGo acc as ts S =
        ((resultSlots (m := SM) as ts).run S).bind fun q => .pure (acc.toList ++ q.1, q.2)
  | as :: ass, t :: ts, S => by
    rw [slotsGo]
    simp only [resultSlots, StateT.run_bind, StateT.run_pure]
    split
    · rename_i o S' h
      rw [slotsGo_eq, h]
      simp only [bind, ChoiceTree.bind_assoc, Array.toList_push, List.append_assoc,
        List.singleton_append]
      rfl
    · simp only [bind, ChoiceTree.bind_assoc]
      rfl
  | [], _, S => by simp [slotsGo, resultSlots, StateT.run, StateT.pure, pure, ChoiceTree.bind]
  | _ :: _, [], S => by simp [slotsGo, resultSlots, StateT.run, StateT.pure, pure, ChoiceTree.bind]

omit [DecidableEq d.Ty] in
theorem argsGo_eq (acc : Array (DVal d)) :
    ∀ (as : List (List Attr)) (vs : List (DVal d)) (S : Memories N unit),
      argsGo acc as vs S =
        ((enterArgs (m := SM) as vs).run S).bind fun q => .pure (acc.toList ++ q.1, q.2)
  | as :: ass, ⟨t, x⟩ :: vs, S => by
    rw [argsGo]
    simp only [enterArgs, StateT.run_bind, StateT.run_pure]
    split
    · rename_i y S' h
      rw [argsGo_eq, h]
      simp only [bind, ChoiceTree.bind_assoc, Array.toList_push, List.append_assoc,
        List.singleton_append]
      rfl
    · simp only [bind, ChoiceTree.bind_assoc]
      rfl
  | [], vs, S => by simp [argsGo, enterArgs, StateT.run, StateT.pure, pure, ChoiceTree.bind]
  | _ :: _, [], S => by simp [argsGo, enterArgs, StateT.run, StateT.pure, pure, ChoiceTree.bind]

theorem leavesGo_eq (acc : Array (DVal d)) :
    ∀ (as : List (List Attr)) (slots : List (Option (DVal d))) (vs : List (DVal d))
      (S : Memories N unit),
      leavesGo acc as slots vs S =
        ((leaveResults (m := SM) as slots vs).run S).bind fun q => .pure (acc.toList ++ q.1, q.2)
  | as :: ass, slots, ⟨t, x⟩ :: vs, S => by
    rw [leavesGo]
    simp only [leaveResults, StateT.run_bind, StateT.run_pure]
    split
    · rename_i y S' h
      rw [leavesGo_eq, h]
      simp only [bind, ChoiceTree.bind_assoc, Array.toList_push, List.append_assoc,
        List.singleton_append]
      rfl
    · simp only [bind, ChoiceTree.bind_assoc]
      rfl
  | [], _, vs, S => by simp [leavesGo, leaveResults, StateT.run, StateT.pure, pure, ChoiceTree.bind]
  | _ :: _, _, [], S => by simp [leavesGo, leaveResults, StateT.run, StateT.pure, pure, ChoiceTree.bind]

omit [DecidableEq d.Ty] in
theorem placeSlots_loop (as : List (List Attr)) (ts : List d.Ty) (S : Memories N unit) :
    placeSlots (ε := ε) as ts S = placeSlotsLoop as ts S := by
  rw [placeSlotsLoop, slotsGo_eq, Array.toList_empty]
  exact (ChoiceTree.bind_pure _).symm

omit [DecidableEq d.Ty] in
theorem placeArgs_loop (as : List (List Attr)) (vs : List (DVal d)) (S : Memories N unit) :
    placeArgs (ε := ε) as vs S = placeArgsLoop as vs S := by
  rw [placeArgsLoop, argsGo_eq, Array.toList_empty]
  exact (ChoiceTree.bind_pure _).symm

theorem placeLeaves_loop (as : List (List Attr)) (slots : List (Option (DVal d)))
    (vs : List (DVal d)) (S : Memories N unit) :
    placeLeaves (ε := ε) as slots vs S = placeLeavesLoop as slots vs S := by
  rw [placeLeavesLoop, leavesGo_eq, Array.toList_empty]
  exact (ChoiceTree.bind_pure _).symm

@[csimp] theorem placeSlots_eq_loop : @placeSlots = @placeSlotsLoop := by
  funext d _ _ ε N unit _ as ts S
  exact placeSlots_loop as ts S

@[csimp] theorem placeArgs_eq_loop : @placeArgs = @placeArgsLoop := by
  funext d _ _ ε N unit _ as vs S
  exact placeArgs_loop as vs S

@[csimp] theorem placeLeaves_eq_loop : @placeLeaves = @placeLeavesLoop := by
  funext d _ _ _ ε N unit _ as slots vs S
  exact placeLeaves_loop as slots vs S

end KoanRef.Machine
