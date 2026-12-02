import AffineShortfall
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Pi

/-! The normalized prescribed-probe expansion and a parity counting
specialization of the numerical affine moment, over characteristic two. -/
namespace WeightedEvaluation

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

def bit (b : Bool) : K := if b then 1 else 0

def rowValue (l m : K) (x y : Bool) : K :=
  l * bit (!x) + m * bit (!y)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A weighted Boolean sum with one supplied probe. The choice of the map Y
is unrestricted, and in particular includes Y(x) = Nx over the binary field. -/
theorem support_expansion (Y : (V → Bool) → V → Bool)
    (probe : (V → Bool) → Bool) (t : V → K) :
    (∑ x : V → Bool, if probe x then ∏ i, rowValue (1+t i) (t i) (x i) (Y x i) else 0) =
    ∑ x : V → Bool, if probe x = true ∧ ∀ i, ¬ (x i = true ∧ Y x i = true) then
      ∏ i, (if x i then t i else if Y x i then 1+t i else 1) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  cases hp : probe x with
  | false => simp
  | true =>
    by_cases h : ∀ i, ¬ (x i = true ∧ Y x i = true)
    · rw [ite_eq_left (show true = true ∧ ∀ i, ¬ (x i = true ∧ Y x i = true) from ⟨rfl, h⟩)]
      simp only [ite_true]
      apply Finset.prod_congr rfl
      intro i _
      have hi := h i
      cases hx : x i <;> cases hy : Y x i <;>
        simp_all [rowValue, bit, add_assoc, CharTwo.add_self_eq_zero]
    · simp only [h, and_false, ite_false, ite_true]
      push Not at h
      obtain ⟨i,hx,hy⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rowValue, bit, hx, hy])

/-- Three different weight pairs on the same pair of truth bits implement
its exact Boolean disjunction, up to a fixed scalar. -/
def gate (a : K) (p q : Bool) : K :=
  (bit p + a * bit q) * (a * bit p + (a+1) * bit q) * ((a+1) * bit p + bit q)

theorem gate_value (a : K) (p q : Bool) :
    gate a p q = if p || q then a*(a+1) else 0 := by
  have h : a + (a+1) = 1 := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have h' : a+1+1 = a := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  cases p <;> cases q <;> simp [gate, bit, h, h', add_comm 1 a, mul_comm]

/-- The numeric moment of the three-fold negative edge clauses is a known
scalar times the parity of the number of independent sets of the input graph. -/
theorem edge_moment {E : Type*} [Fintype E] (s t : E → V) (a : K) :
    (∑ x : V → Bool, ∏ e, gate a (!(x (s e))) (!(x (t e)))) =
    (a*(a+1)) ^ Fintype.card E *
      ((Finset.univ.filter (fun x : V → Bool =>
        ∀ e, ¬ (x (s e) = true ∧ x (t e) = true))).card : K) := by
  classical
  let ok (x : V → Bool) := ∀ e, ¬ (x (s e) = true ∧ x (t e) = true)
  have eq (x : V → Bool) : (∏ e, gate a (!(x (s e))) (!(x (t e)))) =
      if ok x then (a*(a+1)) ^ Fintype.card E else 0 := by
    by_cases h : ∀ e, ¬ (x (s e) = true ∧ x (t e) = true)
    · have good : ok x := h
      have hg (e : E) : gate a (!(x (s e))) (!(x (t e))) = a*(a+1) := by
        have hh := h e
        cases hs : x (s e) <;> cases ht : x (t e) <;> simp_all [gate_value]
      simp [hg, good]
    · have good : ¬ ok x := h
      push Not at h
      obtain ⟨e,hs,ht⟩ := h
      simp only [good, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [gate_value, hs, ht])
  simp_rw [eq]
  rw [← Finset.sum_filter]
  simp [ok, mul_comm]

omit [CharP K 2] in
/-- The cube moment reduces exactly to the moment on the jointly feasible
slice, in any bijective parametrization of that slice. -/
theorem scalar_slice {X I U : Type*} [Fintype X] [Fintype I] [Fintype U]
    (test : I → X → Bool) (scale : I → K) (rest : X → K)
    (param : U ≃ {x : X // ∀ i, test i x = true}) :
    (∑ x, (∏ i, if test i x then scale i else 0) * rest x) =
      (∏ i, scale i) * ∑ u, rest (param u).val := by
  classical
  let ok (x : X) := ∀ i, test i x = true
  have term (x : X) : (∏ i, if test i x then scale i else 0) * rest x =
      if ok x then (∏ i, scale i) * rest x else 0 := by
    by_cases h : ok x
    · have hh : ∀ i, test i x = true := h
      simp [h, hh]
    · have hh : ¬ ∀ i, test i x = true := h
      push Not at hh
      obtain ⟨i, hi⟩ := hh
      simp only [h, ite_false]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  simp_rw [term]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ x : {x : X // ∀ i, test i x = true}, rest x.val :=
      Finset.sum_subtype _ (by intro x; simp [ok]) rest
    _ = _ := (param.sum_comp (fun x => rest x.val)).symm

omit [CharP K 2] in
/-- A nonzero weighted clause moment has a nonzero literal specialization
with nonzero original weight. Other clauses are absorbed into rest. -/
theorem nonzero_literal {X J : Type*} [Fintype X] [Fintype J]
    (rest : X → K) (w : J → K) (truth : J → X → K)
    (hit : (∑ x, rest x * ∑ j, w j * truth j x) ≠ 0) :
    ∃ j, w j ≠ 0 ∧ (∑ x, rest x * truth j x) ≠ 0 := by
  classical
  by_contra! nohit
  apply hit
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    ∑ x, rest x * (w j * truth j x) = w j * ∑ x, rest x * truth j x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ac_rfl
    _ = 0 := by
      by_cases h : w j = 0
      · simp [h]
      · simp [nohit j h]

end WeightedEvaluation
