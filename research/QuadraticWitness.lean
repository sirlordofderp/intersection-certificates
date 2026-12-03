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

/-- A target-normalized quadratic cannot change anywhere on a product of local
model sets if every single move has zero increment and the polar vanishes
between genuine spanning representatives from distinct blocks. -/
theorem product_probe_invariant {K V W I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (q : V → W) (q0 : q 0 = 0)
    (B : V →ₗ[K] V →ₗ[K] W)
    (polar : ∀ x y, q (x+y) = q x + q y + B x y)
    (reps : I → Set V) (h : I → V) (covered : ∀ i, h i ∈ Submodule.span K (reps i))
    (single : ∀ i, q (h i) = 0)
    (cross : ∀ i j, i ≠ j → ∀ u ∈ reps i, ∀ v ∈ reps j, B u v = 0)
    (s : Finset I) : q (∑ i ∈ s, h i) = 0 := by
  have orth (i j : I) (hne : i ≠ j) : B (h i) (h j) = 0 := by
    have left : Submodule.span K (reps i) ≤ (B.flip (h j)).ker := by
      apply Submodule.span_le.mpr
      intro u hu
      have right : Submodule.span K (reps j) ≤ (B u).ker :=
        Submodule.span_le.mpr (fun v hv => cross i j hne u hu v hv)
      exact right (covered j)
    exact left (covered i)
  rw [section_sum q q0 B polar h orth s]
  simp [single]

/-- Saturation takes the existential image in a binary translation fiber. -/
def satDir {I V : Type*} [Add V] (d : V) (p : I → V → Prop) : I → V → Prop :=
  fun i x => p i x ∨ p i (x+d)

def Private {I V : Type*} [Add V] (d : V) (p : I → V → Prop) : Prop :=
  ∃ i, ∀ j, j ≠ i → ∀ x, p j (x+d) ↔ p j x

theorem private_joint_lift {I V : Type*} [Add V] (p : I → V → Prop) (d x : V)
    (h : Private d p) :
    (∀ i, satDir d p i x) ↔ (∀ i, p i x) ∨ ∀ i, p i (x+d) := by
  obtain ⟨i,hi⟩ := h
  constructor
  · intro ok
    rcases ok i with h | h
    · left
      intro j
      by_cases eq : j = i
      · simpa [eq] using h
      · exact (ok j).elim id (hi j eq x).mp
    · right
      intro j
      by_cases eq : j = i
      · simpa [eq] using h
      · exact (ok j).elim (hi j eq x).mpr id
  · rintro (all | all) i
    · exact Or.inl (all i)
    · exact Or.inr (all i)

def PrivateFlag {I V : Type*} [Add V] (p : I → V → Prop) : List V → Prop
  | [] => True
  | d :: tail => Private d p ∧ PrivateFlag (satDir d p) tail

/-- Projecting any direction preserves all later private flags, including
directions which have become invisible to every row. -/
theorem privateFlag_project {I V : Type*} [AddCommGroup V] (ds : List V)
    (p : I → V → Prop) (e : V) (h : PrivateFlag p ds) :
    PrivateFlag (satDir e p) ds := by
  induction ds generalizing p with
  | nil => trivial
  | cons d tail ih =>
    obtain ⟨⟨i,hi⟩,rest⟩ := h
    constructor
    · refine ⟨i, fun j hj x => ?_⟩
      dsimp [satDir]
      rw [hi j hj x, add_right_comm x d e, hi j hj (x+e)]
    · have commute : satDir d (satDir e p) = satDir e (satDir d p) := by
        funext j x
        apply propext
        simp only [satDir, add_right_comm x d e]
        tauto
      rw [commute]
      exact ih (satDir d p) rest

/-- On a guard constant along a fiber, both values violate a scalar Boolean
row exactly when the guard holds, the derivative is zero and one value violates. -/
theorem guarded_bad_fiber (g g' q delta : Bool) (stable : g' = g) :
    ((g = true ∧ q = true) ∧ (g' = true ∧ (q ^^ delta) = true)) ↔
      (g = true ∧ delta = false ∧ q = true) := by
  subst g'
  cases g <;> cases q <;> cases delta <;> decide

/-- Eliminating one side of a partial inner product leaves a forced test
precisely when all coefficients on that side vanish. -/
theorem inner_block_fiber {I K : Type*} [Fintype I] [Field K]
    (v : I → K) (b : K) :
    (∃ u : I → K, (∑ i, u i * v i) + b = 0) ↔
      (∃ i, v i ≠ 0) ∨ b = 0 := by
  classical
  constructor
  · rintro ⟨u,hu⟩
    by_cases h : ∃ i, v i ≠ 0
    · exact Or.inl h
    · push Not at h
      exact Or.inr (by simpa [h] using hu)
  · rintro (⟨j,hj⟩ | rfl)
    · refine ⟨fun i => if j = i then -b / v j else 0, ?_⟩
      simp [ite_mul, div_mul_cancel₀ _ hj]
    · exact ⟨fun _ => 0, by simp⟩

/-- At a compatible term of minimum size, extending by base choices reads
exactly its coefficient. The polynomial may have arbitrarily large degree. -/
theorem anchored_min_term {A K : Type*} [DecidableEq A] [AddCommMonoid K]
    (terms : Finset (Finset A)) (a : Finset A → K) (s : Finset A)
    (hs : s ∈ terms) (minimal : ∀ t ∈ terms, s.card ≤ t.card) :
    (∑ t ∈ terms, if t ⊆ s then a t else 0) = a s := by
  classical
  rw [Finset.sum_eq_single s]
  · simp
  · intro t ht hne
    have hnot : ¬ t ⊆ s := fun inc =>
      (Nat.not_lt_of_ge (minimal t ht)) (Finset.card_lt_card (ssubset_of_subset_of_ne inc hne))
    simp [hnot]
  · simp [hs]

/-- Every scalar polar of rank less than the probe-space dimension has a
nonzero radical direction in that space, regardless of its coordinates. -/
theorem probe_hits_kernel {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (B : V →ₗ[K] W) (D : Submodule K V)
    (lt : Module.finrank K (LinearMap.range B) < Module.finrank K D) :
    ∃ x : D, x ≠ 0 ∧ B x.val = 0 := by
  classical
  by_contra! none
  let f := B.rangeRestrict.comp D.subtype
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    have zero : B (x-y : D).val = 0 := by
      change B (x.val - y.val) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val eq
    exact none (x-y) (sub_ne_zero.mpr ne) zero
  exact (Nat.not_le_of_gt lt) (LinearMap.finrank_le_finrank_of_injective (f := f) inj)

/-- A squarefree equation without the top coefficient cannot exclude just
the top corner of a Boolean cube. This applies separately to every equation. -/
theorem missing_corner {I E : Type*} [DecidableEq I] [AddCommGroup E]
    (s : Finset I) (a : Finset I → E) (top : a s = 0)
    (proper : ∀ t ⊂ s, (∑ u ∈ t.powerset, a u) = 0) :
    (∑ u ∈ s.powerset, a u) = 0 := by
  classical
  have vanish (t : Finset I) (ht : t ⊆ s) : a t = 0 := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases h : t = s
      · simpa [h] using top
      · have whole := proper t (ssubset_of_subset_of_ne ht h)
        rw [← sum_erase_add _ a (mem_powerset.mpr (Subset.rfl : t ⊆ t))] at whole
        have rest : (∑ u ∈ t.powerset.erase t, a u) = 0 := by
          apply sum_eq_zero
          intro u hu
          obtain ⟨hne,hsub⟩ := mem_erase.mp hu
          exact ih u (ssubset_of_subset_of_ne (mem_powerset.mp hsub) hne)
            ((mem_powerset.mp hsub).trans ht)
        simpa [rest] using whole
  exact sum_eq_zero fun u hu => vanish u (mem_powerset.mp hu)

end QuadraticWitness
