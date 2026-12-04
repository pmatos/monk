import Koan.Execution.CallbackTrace

/-!
# Rendering a nested external-call trace

The explicit work list writes the public projection on a bounded native
stack, even when callbacks nest deeply. A suspended callback closes its
nested trace without inventing returned values or an external answer.
-/

namespace KoanRef.CallbackReport

open Koan.CallbackTrace

variable {E A R T : Type}

/-- Render the value of the event, the value of a final answer, the fields
of the callback request, and the value reported on callback return. -/
structure Format (E A R T : Type) where
  event : E → String
  answer : A → String
  requestFields : R → String
  returned : T → String

inductive Pending (E A R T : Type) where
  | events (rest : List (Observation E A R T)) (comma : Bool)
  | event (o : Observation E A R T)
  | callback (x : Exchange E A R T)
  | back (returned : Option (T × Exchange E A R T))

noncomputable def Pending.weight : Pending E A R T → Nat
  | .events xs _ => 8 * sizeOf xs + 3
  | .event o => 8 * sizeOf o + 2
  | .callback x => 8 * sizeOf x + 1
  | .back r => 8 * sizeOf r + 2

def render (fmt : Format E A R T) (trace : List (Observation E A R T)) : String :=
  write [.events trace false] ["["]
where
  write (pending : List (Pending E A R T)) (rev : List String) : String :=
    match pending with
    | [] => String.join (("]" :: rev).reverse)
    | .events [] _ :: rest => write rest rev
    | .events (o :: os) comma :: rest =>
      write (.event o :: .events os true :: rest) (if comma then "," :: rev else rev)
    | .event (.event e x) :: rest =>
      let rev := fmt.event e :: "{\"event\":" :: rev
      match x with
      | .done a => write rest ("}" :: fmt.answer a :: ",\"answer\":" :: rev)
      | .callback req nested returned =>
        write (.events nested false :: .back returned :: rest)
          (",\"trace\":[" :: fmt.requestFields req :: ",\"callbacks\":[{" :: rev)
    | .callback (.done a) :: rest => write rest ("}" :: fmt.answer a :: "],\"answer\":" :: rev)
    | .callback (.callback req nested returned) :: rest =>
      write (.events nested false :: .back returned :: rest)
        (",\"trace\":[" :: fmt.requestFields req :: ",{" :: rev)
    | .back none :: rest => write rest ("]}]}" :: rev)
    | .back (some (t, x)) :: rest =>
      write (.callback x :: rest) ("}" :: fmt.returned t :: "],\"returned\":" :: rev)
  termination_by (pending.map Pending.weight).sum
  decreasing_by
    all_goals simp [Pending.weight, List.map_cons, List.sum_cons]
    all_goals omega

end KoanRef.CallbackReport
