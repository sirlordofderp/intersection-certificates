import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace PhaseCover

open Finset
variable {X S I : Type*} [Fintype X] [Fintype S] [Fintype I]

def transform (M : S → X → ℝ) (f : X → ℝ) (s : S) : ℝ :=
  ∑ x, M s x * f x

/-- A violated constraint exchanges pairs of frequencies with opposite
signed contributions. The test sign need only transport on the live spectrum. -/
theorem cancellation (M : S → X → ℝ) (H : S → ℝ) (f : X → ℝ)
    (shift : Equiv.Perm S) (sign : ℝ) (sgn : sign * sign = 1)
    (failed : ∀ x, f x ≠ 0 → ∀ s, M (shift s) x = -sign * M s x)
    (transport : ∀ s, transform M f s ≠ 0 → H (shift s) = sign * H s) :
    ∑ s, H s * transform M f s = 0 := by
  have move (s : S) : transform M f (shift s) = -sign * transform M f s := by
    unfold transform
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    by_cases h : f x = 0
    · simp [h]
    · rw [failed x h s, mul_assoc]
  have pair (s : S) :
      H (shift s) * transform M f (shift s) = -(H s * transform M f s) := by
    rw [move]
    by_cases h : transform M f s = 0
    · simp [h]
    · rw [transport s h]
      linear_combination -(H s * transform M f s) * sgn
  have h := Equiv.sum_comp shift (fun s => H s * transform M f s)
  simp only [pair, sum_neg_distrib] at h
  linarith

/-- Any real linear combination with zero dual correlation leaves
at least one unit of total squared error against the constant function. -/
theorem residual_bound (M : S → X → ℝ) (H : S → ℝ) (D : ℝ)
    (pos : 0 < D)
    (parseval : ∀ r, ∑ s, (transform M r s)^2 = D * ∑ x, (r x)^2)
    (size : ∑ s, (H s)^2 ≤ D)
    (unit : ∑ s, H s * transform M (fun _ => 1) s = D)
    (f : I → X → ℝ) (c : I → ℝ)
    (ann : ∀ i, ∑ s, H s * transform M (f i) s = 0) :
    1 ≤ ∑ x, (1 - ∑ i, c i * f i x)^2 := by
  let r : X → ℝ := fun x => 1 - ∑ i, c i * f i x
  have tr (s : S) : transform M r s =
      transform M (fun _ => 1) s - ∑ i, c i * transform M (f i) s := by
    simp only [transform, r, mul_sub, mul_sum, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  have dual : ∑ s, H s * transform M r s = D := by
    simp only [tr, mul_sub, sum_sub_distrib, mul_sum, unit]
    rw [sum_comm (s := univ) (t := univ) (f := fun s i => H s * (c i * transform M (f i) s))]
    have aux (i : I) : ∑ s, H s * (c i * transform M (f i) s) = 0 := by
      simp_rw [mul_left_comm (H _) (c i)]
      rw [← mul_sum, ann, mul_zero]
    simp [aux]
  have sq : 0 ≤ ∑ s, ((transform M r s)^2 + (H s)^2 - 2 * (H s * transform M r s)) :=
    sum_nonneg fun s _ => by nlinarith [sq_nonneg (transform M r s - H s)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, dual, parseval] at sq
  change 1 ≤ ∑ x, (r x)^2
  apply le_of_mul_le_mul_left _ pos
  linarith

/-- The actual gain test needs only one support condition at a model. -/
theorem small_error (r : X → ℝ) (model : X → Prop)
    (preserve : ∀ x, model x → r x = 1)
    (err : ∑ x, (r x)^2 < 1) : ¬ ∃ x, model x := by
  rintro ⟨x, hx⟩
  have h := single_le_sum (f := fun a => (r a)^2) (fun a _ => sq_nonneg _) (mem_univ x)
  rw [preserve x hx, one_pow] at h
  exact (not_le.mpr err) h

/-- If all local zero tests together have odd parity, signed corrections
on their respective failure regions telescope to one at every point. -/
theorem telescope (m : ℕ) (p : ℕ → ℚ) (bad : ℕ → Prop) [DecidablePred bad]
    (start : p 0 = 1) (last : p m = -1)
    (step : ∀ i < m, ¬ bad i → p (i+1) = p i) :
    (∑ i ∈ range m, if bad i then (p i - p (i+1))/2 else 0) = 1 := by
  have eq (i : ℕ) (hi : i ∈ range m) :
      (if bad i then (p i - p (i+1))/2 else 0) = (p i - p (i+1))/2 := by
    split
    · rfl
    · next h => simp [step i (mem_range.mp hi) h]
  rw [sum_congr rfl eq]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_range_sub', start, last]
  norm_num

/-- Pair a strict half of a signed sum. All paired terms disappear,
so a bound for the boundary alone controls the remaining correlation. -/
theorem boundary_only [DecidableEq S] (f : S → ℝ) (paired : Finset S)
    (swap : Equiv.Perm S) (stable : ∀ s, swap s ∈ paired ↔ s ∈ paired)
    (opp : ∀ s ∈ paired, f (swap s) = -f s) :
    ∑ s, f s = ∑ s ∈ pairedᶜ, f s := by
  classical
  have z : (∑ s ∈ paired, f (swap s)) = ∑ s ∈ paired, f s := by
    apply sum_bij (fun s _ => swap s)
    · exact fun s hs => (stable s).mpr hs
    · exact fun _ _ _ _ h => swap.injective h
    · intro s hs
      refine ⟨swap.symm s, (stable _).mp ?_, by simp⟩
      simpa using hs
    · intros; rfl
  rw [sum_congr rfl opp, sum_neg_distrib] at z
  have zero : ∑ s ∈ paired, f s = 0 := by linarith
  rw [← sum_add_sum_compl paired f, zero, zero_add]

/-- Lower bound on total absolute coefficient mass from a test function.
The error term is its actual correlation with the residual. -/
theorem mass_bound (f : I → X → ℝ) (c : I → ℝ) (test : X → ℝ)
    (b e : ℝ) (small : ∀ i, |∑ x, test x * f i x| ≤ b)
    (error : ∑ x, test x * (1 - ∑ i, c i * f i x) ≤ e) :
    (∑ x, test x) - e ≤ (∑ i, |c i|) * b := by
  have h : ∑ x, test x * (∑ i, c i * f i x) ≤ (∑ i, |c i|) * b := by
    simp only [mul_sum]
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro i _
    simp_rw [mul_left_comm (test _) (c i)]
    rw [← mul_sum]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (small i) (abs_nonneg _)
  simp only [mul_sub, mul_one, sum_sub_distrib] at error
  linarith

/-- A period in a partial sum allows a prescribed target to be tested
in a quotient even when all remaining factors are unrestricted. -/
theorem quotient_lift {V Y : Type*} [AddCommGroup V] [AddCommGroup Y]
    (P : V →+ Y) (A B : Set V) (t : V)
    (stable : ∀ a ∈ A, ∀ d, P d = 0 → a + d ∈ A) :
    (∃ a ∈ A, ∃ b ∈ B, P a + P b = P t) ↔
    (∃ a ∈ A, ∃ b ∈ B, a + b = t) := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    have z : P (t - (a+b)) = 0 := by rw [map_sub, map_add, h, sub_self]
    refine ⟨_, stable a ha _ z, b, hb, ?_⟩
    rw [add_right_comm, add_comm, sub_add_cancel]
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a, ha, b, hb, by rw [← map_add, h]⟩

end PhaseCover
