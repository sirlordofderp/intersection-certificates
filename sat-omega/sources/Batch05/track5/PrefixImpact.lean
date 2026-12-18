import Mathlib.Data.List.Basic

namespace GSD.B05.PrefixImpact

/-- Named prefix AND gates, with the carried value before the next gate. -/
def gates : Bool → List Bool → List Bool
  | _, [] => []
  | a, x::xs => (a && x) :: gates (a && x) xs

/-- Cellwise Hamming cost, the inputs used below have equal lengths;
unpaired cells have cost one as well. -/
def dist : List Bool → List Bool → Nat
  | [], ys => ys.length
  | _::xs, [] => xs.length + 1
  | x::xs, y::ys => (if x = y then 0 else 1) + dist xs ys

theorem tail_cost (n : Nat) :
  dist (gates false (List.replicate n true))
       (gates true (List.replicate n true)) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, gates, dist, ih, Nat.add_comm]

/-- Flip just the cell following j ones, with n further ones. -/
theorem one_input_change (j n : Nat) :
  dist (List.replicate j true ++ false :: List.replicate n true)
       (List.replicate j true ++ true :: List.replicate n true) = 1 := by
  have h (k : Nat) : dist (List.replicate k true) (List.replicate k true) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ, dist] using ih
  induction j with
  | zero => simp [dist, h]
  | succ j ih => simpa [List.replicate_succ, dist] using ih

theorem named_output_change (j n : Nat) :
  dist (gates true (List.replicate j true ++ false :: List.replicate n true))
       (gates true (List.replicate j true ++ true :: List.replicate n true)) = n + 1 := by
  induction j with
  | zero => simp [gates, dist, tail_cost, Nat.add_comm]
  | succ j ih => simpa [List.replicate_succ, gates, dist] using ih

#print axioms tail_cost
#print axioms one_input_change
#print axioms named_output_change
end GSD.B05.PrefixImpact
