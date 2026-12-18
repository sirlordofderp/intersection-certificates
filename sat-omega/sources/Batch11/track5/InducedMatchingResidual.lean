import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace SAT.B11.InducedMatchingResidual

-- Residual restricted to an induced matching of pairs. A true bit marks a zero endpoint.
def legal {I : Type} (a b : I → Bool) : Prop := ∀ i, ¬(a i = true ∧ b i = true)
def single {I : Type} [DecidableEq I] (j : I) (i : I) : Bool := decide (i=j)

theorem single_distinguishes {I : Type} [DecidableEq I] (a : I → Bool) (j : I) :
    legal a (single j) ↔ a j = false := by
  constructor
  · intro ok
    cases h : a j with
    | false => rfl
    | true => exact False.elim (ok j ⟨h,by simp [single]⟩)
  · intro hj i h
    have eq : i=j := by simpa [single] using h.2
    subst i
    rw [hj] at h
    exact Bool.noConfusion h.1

theorem residual_count {n : Nat} {S : Type} [Fintype S]
    (store : (Fin n → Bool) → S) (read : S → (Fin n → Bool) → Prop)
    (contract : ∀ a j, read (store a) (single j) ↔ legal a (single j)) :
    2 ^ n ≤ Fintype.card S := by
  have inj : Function.Injective store := by
    intro a b hab
    funext j
    have eq : a j = false ↔ b j = false := by
      rw [←single_distinguishes a,←single_distinguishes b,←contract a,←contract b,hab]
    cases ha : a j <;> cases hb : b j <;> simp_all
  simpa using Fintype.card_le_of_injective store inj

end SAT.B11.InducedMatchingResidual
