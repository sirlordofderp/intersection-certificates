import Mathlib.Data.Fintype.BigOperators

namespace SATOmega.C75.DoubleIncidence
open BigOperators

-- Each edge has one tail and one head. Edge values are actual bits, counted in Nat.
def localCount {V E : Type} [DecidableEq V] [Fintype E]
    (tail head : E → V) (bit : E → Nat) (v : V) : Nat :=
  (∑ e, if tail e = v then bit e else 0) + (∑ e, if head e = v then bit e else 0)

theorem port_sum {V E : Type} [DecidableEq V] [Fintype E] [Fintype V]
    (p : E → V) (w : E → Nat) : (∑ v, ∑ e, if p e = v then w e else 0) = ∑ e, w e := by
  rw [Finset.sum_comm]
  simp

theorem total_twice {V E : Type} [DecidableEq V] [Fintype E] [Fintype V]
    (p q : E → V) (w : E → Nat) :
    (∑ v, localCount p q w v) = (∑ e, w e) + (∑ e, w e) := by
  simp only [localCount, Finset.sum_add_distrib, port_sum]

-- charge(v) is the prescribed residue, supplied as a natural number;
-- local satisfaction is the existence of a nonnegative integer slack.
theorem no_odd_charge {V E : Type} [DecidableEq V] [Fintype E] [Fintype V]
    (p q : E → V) (w : E → Nat) (charge : V → Nat)
    (odd : (∑ v, charge v) % 2 = 1) :
    ¬ ∃ k : V → Nat, ∀ v, localCount p q w v = charge v + (k v + k v) := by
  rintro ⟨k,h⟩
  have hh : (∑ v, localCount p q w v) = (∑ v, charge v) + ((∑ v, k v) + (∑ v, k v)) := by
    simp only [h, Finset.sum_add_distrib]
  rw [total_twice] at hh
  omega

end SATOmega.C75.DoubleIncidence
