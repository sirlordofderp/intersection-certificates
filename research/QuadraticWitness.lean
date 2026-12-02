import WeightedEvaluation
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Algebra behind coordinated sections and low-degree observation of a binary map. -/
namespace QuadraticWitness
open Finset
open scoped BigOperators

/-- A scalar polar form that vanishes on H times H loses at most two ranks
per discarded dimension. This gives the quantitative section guarantee. -/
theorem isotropic_rank_bound {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : V →ₗ[K] Module.Dual K V) (H : Submodule K V)
    (iso : ∀ x ∈ H, ∀ y ∈ H, B x y = 0) :
    Module.finrank K (LinearMap.range B) ≤ 2 * (Module.finrank K V - Module.finrank K H) := by
  let C := B.comp H.subtype
  have image : LinearMap.range C ≤ H.dualAnnihilator := by
    rintro z ⟨x,rfl⟩
    exact (H.mem_dualAnnihilator _).mpr (iso x x.property)
  let e : LinearMap.ker C →ₗ[K] LinearMap.ker B :=
    { toFun := fun x => ⟨(x.val : V), x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective e := by
    intro x y h
    have hv := congrArg (fun z : LinearMap.ker B => (z : V)) h
    exact Subtype.ext (Subtype.ext hv)
  have hi := Submodule.finrank_mono image
  have hk := LinearMap.finrank_le_finrank_of_injective (f := e) inj
  have h1 := LinearMap.finrank_range_add_finrank_ker B
  have h2 := LinearMap.finrank_range_add_finrank_ker C
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  omega

/-- On a family of mutually orthogonal directions the quadratic map adds
exactly. Input and output bases need not be given. -/
theorem section_sum {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (q : V → W) (q0 : q 0 = 0)
    (b : V →ₗ[K] V →ₗ[K] W) (polar : ∀ x y, q (x+y) = q x + q y + b x y)
    (h : I → V) (orth : ∀ i j, i ≠ j → b (h i) (h j) = 0) (s : Finset I) :
    q (∑ i ∈ s, h i) = ∑ i ∈ s, q (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q0
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, polar, ih, map_sum]
    have hz : ∑ j ∈ s, b (h i) (h j) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact orth i j (fun he => hi (he ▸ hj))
    rw [hz, add_zero]

/-- Every translate of an isotropic binary subspace has a single affine
formula, including its offset. This is the scalar-to-flat conversion identity. -/
theorem shifted_section {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (q : V → W) (q0 : q 0 = 0)
    (b : V →ₗ[K] V →ₗ[K] W) (polar : ∀ x y, q (x+y) = q x + q y + b x y)
    (h : I → V) (orth : ∀ i j, i ≠ j → b (h i) (h j) = 0) (z : V) (s : Finset I) :
    q (z + ∑ i ∈ s, h i) = q z + ∑ i ∈ s, (q (h i) + b z (h i)) := by
  rw [polar, section_sum q q0 b polar h orth, map_sum, sum_add_distrib, add_assoc]

/-- Low-weight samples span the full evaluation range of a squarefree
polynomial with vector coefficients. The subgroup can in particular be the
binary span of augmented input/output samples. -/
theorem low_weight_span {I E : Type*} [AddCommGroup E] (U : AddSubgroup E)
    (a : Finset I → E) (d : ℕ) (high : ∀ s, d < s.card → a s = 0)
    (samples : ∀ s : Finset I, s.card ≤ d → (∑ t ∈ s.powerset, a t) ∈ U)
    (x : Finset I) : (∑ t ∈ x.powerset, a t) ∈ U := by
  classical
  have allc (s : Finset I) : a s ∈ U := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.card ≤ d
      · have hm : s ∈ s.powerset := mem_powerset.mpr (by rfl)
        have rest : (∑ t ∈ s.powerset.erase s, a t) ∈ U := by
          apply U.sum_mem
          intro t ht
          obtain ⟨hne,hsub⟩ := mem_erase.mp ht
          exact ih t (ssubset_of_subset_of_ne (mem_powerset.mp hsub) hne)
        have whole := samples s hs
        rw [← sum_erase_add _ a hm] at whole
        simpa using U.sub_mem whole rest
      · rw [high s (lt_of_not_ge hs)]
        exact U.zero_mem
  exact U.sum_mem (fun t _ => allc t)

/-- Every linear identity shared by the actual observation-graph samples
holds on the computed span, including its slice over a prescribed target. -/
theorem observed_identity {K E V Z : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
    (A : E →ₗ[K] Z) (B : V →ₗ[K] Z) (G : Set (E × V))
    (valid : ∀ p ∈ G, A p.1 = B p.2) (p : E × V)
    (hp : p ∈ Submodule.span K G) : A p.1 = B p.2 := by
  let err := A.comp (LinearMap.fst K E V) - B.comp (LinearMap.snd K E V)
  have hh : Submodule.span K G ≤ LinearMap.ker err := Submodule.span_le.mpr
    (by intro x hx; simpa [err, LinearMap.mem_ker, sub_eq_zero] using valid x hx)
  simpa [err, LinearMap.mem_ker, sub_eq_zero] using hh hp

/-- The mixed second difference of cubing in characteristic two vanishes
only for dependent pairs of binary directions. -/
theorem cube_polar {K : Type*} [Field K] [CharP K 2] (u v : K) :
    (u+v)^3 = u^3 + v^3 + u*v*(u+v) := by
  rw [show (u+v)^3 = (u+v)^2*(u+v) by ring, CharTwo.add_sq]
  ring

theorem cube_second_difference {K : Type*} [Field K] [CharP K 2] (b u v : K) :
    (b+u+v)^3 + (b+u)^3 + (b+v)^3 + b^3 = u*v*(u+v) := by
  rw [cube_polar (b+u) v, cube_polar b u, cube_polar b v]
  have h4 : (4 : K) = 0 := by
    rw [show (4 : K) = 2*2 by norm_num, CharTwo.two_eq_zero, zero_mul]
  ring_nf
  simp [CharTwo.two_eq_zero, h4]

theorem cube_polar_ne {K : Type*} [Field K] [CharP K 2] {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : u*v*(u+v) ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero hu hv)
  intro hz
  apply huv
  calc
    u = (u+v)+v := by simp [add_assoc, CharTwo.add_self_eq_zero]
    _ = v := by rw [hz, zero_add]

end QuadraticWitness
