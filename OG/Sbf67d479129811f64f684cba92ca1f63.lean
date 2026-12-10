import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi

/-! A Mathlib-only port of the coordinate flip in `CutDegree.top_zero` for
OpenGoat's PARITY-SUBCUBE-ZERO. Parity balance on a subcube is folklore.
Task: https://opengoat.com/c/pnp/t/e8d4f987d2cae67e897e5528561c91973742244fdd1c0a4eaf16ed463de9bdbd.json
From the repository root run `lake env lean OG/Sbf67d479129811f64f684cba92ca1f63.lean`. -/

open scoped BigOperators

theorem OG.Sbf67d479129811f64f684cba92ca1f63 :
    ∀ (n : ℕ) (ρ : Fin n → Option Bool), (∃ i, ρ i = none) →
      ∑ a ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun a => ∀ i b, ρ i = some b → a i = b),
        (-1 : ℤ) ^ ((Finset.univ : Finset (Fin n)).filter (fun t => a t = true)).card = 0 := by
  classical
  intro n ρ ⟨i, hi⟩
  let flip (a : Fin n → Bool) := Function.update a i (!a i)
  have outside (a : Fin n → Bool) (j : Fin n) (h : j ≠ i) : flip a j = a j :=
    Function.update_of_ne h ..
  have inv : Function.Involutive flip := by
    intro a
    ext j
    by_cases h : j = i
    · subst j; simp [flip]
    · rw [outside _ _ h, outside _ _ h]
  let cube := Finset.univ.filter (fun a : Fin n → Bool => ∀ j b, ρ j = some b → a j = b)
  have stays (a : Fin n → Bool) (ha : a ∈ cube) : flip a ∈ cube := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro j b hb
    have h : j ≠ i := by rintro rfl; simp [hi] at hb
    exact (outside a j h).trans ((Finset.mem_filter.mp ha).2 j b hb)
  let sign (a : Fin n → Bool) := (-1 : ℤ) ^ (Finset.univ.filter (fun t => a t = true)).card
  let term (a : Fin n → Bool) (j : Fin n) := if a j then (-1 : ℤ) else 1
  have asProd (a : Fin n → Bool) : sign a = ∏ j, term a j := by
    simp [sign, term, ← Finset.prod_filter]
  have neg (a : Fin n → Bool) : sign (flip a) = -sign a := by
    have rest : (∏ j ∈ Finset.univ.erase i, term (flip a) j) =
        ∏ j ∈ Finset.univ.erase i, term a j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [term, outside _ _ (Finset.ne_of_mem_erase hj)]
    rw [asProd, asProd, ← Finset.mul_prod_erase Finset.univ (term (flip a)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (term a) (Finset.mem_univ i), rest]
    cases h : a i <;> simp [term, flip, h]
  have swap : (∑ a ∈ cube, sign (flip a)) = ∑ a ∈ cube, sign a :=
    Finset.sum_equiv inv.toPerm (fun a => ⟨stays a, fun h => inv a ▸ stays (flip a) h⟩)
      (fun _ _ => rfl)
  simp only [neg, Finset.sum_neg_distrib] at swap
  change ∑ a ∈ cube, sign a = 0
  omega
