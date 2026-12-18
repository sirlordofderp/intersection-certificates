import Mathlib.Tactic

namespace SAT.B11.RandomTapeBound
open BigOperators
/-- Count successful (tape,word) pairs; tape multiplicities permit finite rational mixtures. -/
theorem weighted_double_count {R X : Type} [Fintype R] [Fintype X]
    (multiplicity : R → Nat) (win : R → X → Nat) :
    (∑ x, ∑ r, multiplicity r * win r x) =
    ∑ r, multiplicity r * ∑ x, win r x := by
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- If at most s words succeed on every tape, and every word has at least k
successful tape tickets, double-counting bounds the two budgets. -/
theorem pointwise_budget {R X : Type} [Fintype R] [Fintype X]
    (multiplicity : R → Nat) (win : R → X → Nat) (s k : Nat)
    (ht : ∀ r, (∑ x, win r x) ≤ s)
    (hw : ∀ x, k ≤ ∑ r, multiplicity r * win r x) :
    Fintype.card X * k ≤ (∑ r, multiplicity r) * s := by
  calc
    Fintype.card X * k = ∑ _x : X, k := by simp
    _ ≤ ∑ x, ∑ r, multiplicity r * win r x := Finset.sum_le_sum (fun x _ => hw x)
    _ = ∑ r, multiplicity r * ∑ x, win r x := weighted_double_count _ _
    _ ≤ ∑ r, multiplicity r * s := Finset.sum_le_sum (fun r _ => Nat.mul_le_mul_left _ (ht r))
    _ = _ := by rw [Finset.sum_mul]
end SAT.B11.RandomTapeBound
