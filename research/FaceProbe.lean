import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! Algebra used to isolate a prescribed odd model by short integer weights. -/
namespace FaceProbe

open Polynomial
open scoped BigOperators Polynomial

/-- A common parameter avoids every direction polynomial when the sum of
their degrees is smaller than the field. No direction oracle is required
to enumerate all possible values of this single parameter. -/
theorem separate_directions {K I : Type*} [Field K] [Fintype K] [Fintype I]
    (f : I → K[X]) (hne : ∀ i, f i ≠ 0)
    (bound : (∑ i, (f i).natDegree) < Fintype.card K) :
    ∃ t : K, ∀ i, (f i).eval t ≠ 0 := by
  classical
  let g := ∏ i, f i
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have hd : g.natDegree < Fintype.card K :=
    (Polynomial.natDegree_prod_le Finset.univ f).trans_lt bound
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card g hg (by
    simpa only [Cardinal.mk_fintype, Nat.cast_lt] using hd)
  refine ⟨t, fun i hi => ht ?_⟩
  simp only [g, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

/-- A unique least exponent survives the sum, even when all higher terms
are allowed to cancel. The multiplier on that summand has constant term one. -/
theorem unique_minimum_detects {K I : Type*} [Field K] [Fintype I]
    (w : I → ℕ) (tail : I → K[X]) (i : I)
    (minimum : ∀ j, j ≠ i → w i < w j) (unit : (tail i).coeff 0 = 1) :
    (∑ j, X ^ w j * tail j) ≠ 0 := by
  classical
  intro h
  have atMin := congrArg (fun p : K[X] => p.coeff (w i)) h
  simp only [finsetSum_coeff, coeff_zero] at atMin
  rw [Finset.sum_eq_single i] at atMin
  · simp [coeff_X_pow_mul', unit] at atMin
  · intro j _ hji
    simp [coeff_X_pow_mul', Nat.not_le.mpr (minimum j hji)]
  · simp

/-- The actual normalized support terms have unit trailing coefficients. -/
theorem isolated_support_sum {K I V : Type*} [Field K] [Fintype I]
    (weight : V → ℕ) (positive : ∀ v, weight v ≠ 0)
    (support boundary : I → Finset V) (best : I)
    (isolated : ∀ j, j ≠ best →
      (∑ v ∈ support best, weight v) < ∑ v ∈ support j, weight v) :
    (∑ j, (X : K[X]) ^ (∑ v ∈ support j, weight v) *
      ∏ v ∈ boundary j, (1 + X ^ weight v)) ≠ 0 := by
  apply unique_minimum_detects _ _ best isolated
  simp [coeff_zero_eq_eval_zero, Polynomial.eval_prod, positive]

end FaceProbe
