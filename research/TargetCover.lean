import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace TargetCover

section Contractions
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- To isolate the plane with coordinates a,b, split the space of test
functionals at each other plane into two subspaces spanning the parent.
The discarded term vanishes on each child. -/
inductive Separates (a b : V →ₗ[K] K) :
    List (V → V → K) → Submodule K V → Prop where
  | base {S} (axes : ∃ u ∈ S, ∃ v ∈ S, a u = 1 ∧ b u = 0 ∧ a v = 0 ∧ b v = 1) :
      Separates a b [] S
  | step {S P Q} {term : V → V → K} {rest}
      (cover : S = P ⊔ Q)
      (left : ∀ x ∈ P, ∀ y ∈ P, term x y = 0)
      (right : ∀ x ∈ Q, ∀ y ∈ Q, term x y = 0)
      (l : Separates a b rest P) (r : Separates a b rest Q) :
      Separates a b (term :: rest) S

/-- A linear coefficient of a decomposable two-form must vanish if the
whole combination contracts to zero on a repeated argument. The other
terms need only admit the displayed separation tree. -/
theorem contraction_zero {a b : V →ₗ[K] K} (c : V →ₗ[K] K)
    {S : Submodule K V} {terms : List (V → V → K)}
    (tree : Separates a b terms S)
    (zero : ∀ x ∈ S, ∀ y ∈ S,
      c x * (a x * b y - b x * a y) + (terms.map (fun f => f x y)).sum = 0) :
    ∀ x ∈ S, c x = 0 := by
  induction tree with
  | @base S axes =>
    obtain ⟨u,hu,v,hv,au,bu,av,bv⟩ := axes
    have cu : c u = 0 := by simpa [au,bu,av,bv] using zero u hu v hv
    intro x hx
    have h : c x * a x = 0 := by simpa [av,bv] using zero x hx v hv
    have h' : c x * (a x + 1) = 0 := by
      simpa [map_add,cu,au,av,bv] using zero (x+u) (S.add_mem hx hu) v hv
    rw [mul_add, h, zero_add, mul_one] at h'
    exact h'
  | @step S P Q term rest cover left right _ _ ihl ihr =>
    have lp : P ≤ S := cover.symm ▸ le_sup_left
    have rq : Q ≤ S := cover.symm ▸ le_sup_right
    have l := ihl (by
      intro x hx y hy
      simpa [left x hx y hy] using zero x (lp hx) y (lp hy))
    have r := ihr (by
      intro x hx y hy
      simpa [right x hx y hy] using zero x (rq hx) y (rq hy))
    intro x hx
    rw [cover] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, l u hu, r v hv, add_zero]

end Contractions

section States
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {I J : Type*}

/-- Multiplication by each coordinate acts on the retained low moments.
Vectors from distinct targets are independent even without commutation
assumptions on an ambient representation. -/
theorem distinct_states (value : I → J → K) (sep : Function.Injective value)
    (v : I → V) (nz : ∀ i, v i ≠ 0) (T : J → V →ₗ[K] V)
    (step : ∀ i j, T j (v i) = value i j • v i) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro g h
    have rest (i : I) (hi : i ∈ s) : g i = 0 := by
      have ne : value i ≠ value a := fun e => ha (sep e ▸ hi)
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      have rel : ∑ k ∈ insert a s, (g k * (value k j - value a j)) • v k = 0 := by
        have h1 := congrArg (T j) h
        rw [map_sum, map_zero] at h1
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
        have ha1 : ∑ k ∈ insert a s, (g k * value k j) • v k = 0 := by
          simpa only [map_smul, step, mul_smul] using h1
        rw [ha1]
        simp only [mul_comm _ (value a j), mul_smul, ← Finset.smul_sum, h,
          smul_zero, sub_zero]
      rw [Finset.sum_insert ha, sub_self, mul_zero, zero_smul, zero_add] at rel
      have eq := ih (fun k => g k * (value k j - value a j)) rel i hi
      exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr hj)
    rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun i hi => by rw [rest i hi, zero_smul]),
      add_zero] at h
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (smul_eq_zero.mp h).resolve_right (nz _)
    exact rest i hi

end States
end TargetCover
