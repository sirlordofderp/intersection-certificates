import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace PairedSection

open Submodule

/-- Linearizing all mixed two by two minors cannot create an off-diagonal
output square in the paired normal form. The cleaned cross columns contain
neither the row's own x coordinate nor the column's x coordinate. -/
theorem mixed_rigidity {I X V : Type*} [AddCommGroup X] [Module (ZMod 2) X]
    [AddCommGroup V] [Module (ZMod 2) V]
    (C : I → X →ₗ[ZMod 2] V) (T : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (x y : I → X) (a : I → V)
    (gen : span (ZMod 2) (Set.range x ∪ Set.range y) = ⊤)
    (own : ∀ i, C i (y i) = a i) (other : ∀ i j, i ≠ j → C i (y j) = 0)
    (clean : ∀ i k, i ≠ k → C i (x k) ∈ span (ZMod 2)
      {v | ∃ l, l ≠ i ∧ l ≠ k ∧ a l = v})
    (sym : ∀ v w, T v w = T w v)
    (mixed : ∀ i j u v, T (C i u) (C j v) = T (C j u) (C i v))
    (i j : I) (hij : i ≠ j) (u : X) :
    T (C i u) (C j u) = 0 := by
  have kill (l b : I) (hne : l ≠ b) (w : X) : T (a l) (C b w) = 0 := by
    rw [← own, mixed, other b l hne.symm, map_zero, LinearMap.zero_apply]
  have cleanZero (b k : I) (hne : b ≠ k) (z : V)
      (hz : ∀ l, l ≠ b → l ≠ k → T z (a l) = 0) : T z (C b (x k)) = 0 := by
    have inc : span (ZMod 2) {v | ∃ l, l ≠ b ∧ l ≠ k ∧ a l = v} ≤ LinearMap.ker (T z) := by
      apply span_le.mpr
      rintro _ ⟨l,hl,hk,rfl⟩
      exact hz l hl hk
    exact inc (clean b k hne)
  have diagonal (k : I) : T (C i (x k)) (C j (x k)) = 0 := by
    by_cases hi : i = k
    · subst k
      exact cleanZero j i hij.symm _ (fun l _ hl => by rw [sym, kill l i hl])
    rw [sym]
    apply cleanZero i k hi
    intro l _ hl
    rw [sym]
    by_cases hj : l = j
    · subst l
      exact cleanZero j k hl _ (fun b hb _ => by rw [sym, ← own j, kill b j hb])
    exact kill l j hj _
  have hu : u ∈ span (ZMod 2) (Set.range x ∪ Set.range y) := by rw [gen]; trivial
  induction hu using Submodule.span_induction with
  | mem v hv =>
    rcases hv with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact diagonal k
    · by_cases h : i = k
      · subst k; rw [other j i hij.symm, map_zero]
      rw [other i k h, map_zero, LinearMap.zero_apply]
  | zero => simp
  | add v w _ _ hv hw =>
    simp only [map_add, LinearMap.add_apply, hv, hw, zero_add, add_zero]
    rw [mixed i j v w, sym (C j v)]
    exact (by decide : ∀ t : ZMod 2, t + t = 0) _
  | smul b v _ hv => simp [map_smul, hv]

/-- The next diagonal entry can always be filled while keeping the growing
principal block invertible. This works over any field, including the binary field. -/
theorem extend_inverse {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : V ≃ₗ[K] V) (b : V) (c : V →ₗ[K] K) :
    ∃ d : K, Function.Bijective (fun x : V × K =>
      (A x.1 + x.2 • b, c x.1 + d * x.2)) := by
  let d := 1 + c (A.symm b)
  let inv := fun y : V × K =>
    let t := y.2 - c (A.symm y.1)
    (A.symm y.1 - t • A.symm b, t)
  refine ⟨d, Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩⟩
  · rintro ⟨v, t⟩
    have eq : c v + d*t - c (A.symm (A v + t • b)) = t := by
      simp only [map_add, map_smul, A.symm_apply_apply, smul_eq_mul, d]
      ring
    change (A.symm (A v + t • b) - (c v + d*t - c (A.symm (A v + t • b))) • A.symm b,
      c v + d*t - c (A.symm (A v + t • b))) = _
    rw [eq, map_add, map_smul, A.symm_apply_apply, add_sub_cancel_right]
  · rintro ⟨v, t⟩
    simp only [inv, d, map_sub, map_smul, A.apply_symm_apply, smul_eq_mul,
      sub_add_cancel, Prod.mk.injEq, true_and]
    ring

/-- The independent signed column shifts found by the algorithm can be
realized at one common translate. -/
theorem shifted_columns {X Y I : Type*} [Add X] [Add Y] [SMul (ZMod 2) Y]
    (F : X → Y) (v : I → X) (q c : I → Y) (obs : X → I → ZMod 2)
    (deriv : ∀ x i, F (x + v i) = F x + (c i + obs x i • q i))
    (onto : Function.Surjective obs) (choice : I → ZMod 2) :
    ∃ x, ∀ i, F (x + v i) = F x + (c i + choice i • q i) := by
  obtain ⟨x,h⟩ := onto choice
  exact ⟨x,fun i => by rw [deriv, h]⟩

/-- Each paired control drives the next control and one test input.
These are actual Boolean product equations. OR is quadratic in binary ANF. -/
def Chain (d : Nat) (q c p l r : Nat → Bool) : Prop :=
  (∀ i < d, (c i && p i) = (c (i+1) || l i) ∧ (l i && r i) = q i) ∧
    (c d && p d) = false

theorem propagate {d : Nat} {q c p l r : Nat → Bool}
    (chain : Chain d q c p l r) (pin : c 0 = false) :
    (∀ i ≤ d, c i = false) ∧ (∀ i < d, l i = false ∧ q i = false) := by
  have step (i : Nat) (hi : i < d) (h : c i = false) :
      c (i+1) = false ∧ l i = false := by
    have gate := (chain.1 i hi).1.symm
    simpa [h] using gate
  have allc (i : Nat) (hi : i ≤ d) : c i = false := by
    induction i with
    | zero => exact pin
    | succ i ih =>
      exact (step i hi (ih (Nat.le_of_lt hi))).1
  refine ⟨allc, ?_⟩
  intro i hi
  have hl := (step i hi (allc i (Nat.le_of_lt hi))).2
  exact ⟨hl, by simpa [hl] using (chain.1 i hi).2.symm⟩

/-- Eliminating all partners and controls under one fixed bit is exactly the
original simultaneous problem, for every number of equations and every source. -/
theorem one_pin_iff {X : Type*} (d : Nat) (tests : X → Nat → Bool) (x : X) :
    (∃ c p l r, Chain d (tests x) c p l r ∧ c 0 = false) ↔
      ∀ i < d, tests x i = false := by
  constructor
  · rintro ⟨c,p,l,r,chain,pin⟩ i hi
    exact ((propagate chain pin).2 i hi).2
  · intro valid
    refine ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, ⟨?_, rfl⟩, rfl⟩
    exact fun i hi => ⟨rfl, (valid i hi).symm⟩

/-- The same obstruction with one quadratic output and no affine pin. -/
theorem one_extra_iff {X : Type*} (d : Nat) (tests : X → Nat → Bool) (x : X) :
    (∃ c p l r, Chain d (tests x) c p l r ∧ (c 0 || p d) = false) ↔
      ∀ i < d, tests x i = false := by
  constructor
  · rintro ⟨c,p,l,r,chain,h⟩
    have pin : c 0 = false ∧ p d = false := by simpa using h
    exact (one_pin_iff d tests x).mp ⟨c,p,l,r,chain,pin.1⟩
  · intro valid
    refine ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false, ⟨?_, rfl⟩, rfl⟩
    exact fun i hi => ⟨rfl, (valid i hi).symm⟩

end PairedSection
