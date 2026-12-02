import DirectedProbe

/-! A parity projection converts an arbitrary family of options at each active
coordinate into one binary directed matrix. No option needs to be selected
globally, and empty option types force the corresponding coordinate to zero. -/
namespace SelectorLift

open Matrix AffineShortfall
open scoped BigOperators

variable {V : Type*} [Fintype V] {J : V → Type*} [∀ i, Fintype (J i)]

/-- Sum the selectors in each option group over the binary field. -/
def project (s : Sigma J → Bit) (i : V) : Bit := ∑ j, s ⟨i,j⟩

/-- Each option is one row. Columns in a common group have identical entries. -/
def matrix (R : (i : V) → J i → V → Bit) : Matrix (Sigma J) (Sigma J) Bit :=
  fun p q => R p.1 p.2 q.1

/-- Pulling a probe back through the projection duplicates its coefficient
throughout each option group. -/
theorem dot_project (a : V → Bit) (s : Sigma J → Bit) :
    (fun q : Sigma J => a q.1) ⬝ᵥ s = a ⬝ᵥ project s := by
  unfold dotProduct project
  rw [Fintype.sum_sigma]
  simp only [Finset.mul_sum]

theorem matrix_mul (R : (i : V) → J i → V → Bit) (s : Sigma J → Bit) (p : Sigma J) :
    (matrix R *ᵥ s) p = R p.1 p.2 ⬝ᵥ project s := dot_project _ _

/-- Every lifted model projects to an original model, even if several
selectors in the same group are active. -/
theorem project_model (R : (i : V) → J i → V → Bit) (s : Sigma J → Bit)
    (hs : DirectedProbe.Model (matrix R) s) :
    DirectedProbe.ChoiceModel (fun i => Set.range (R i)) (project s) := by
  classical
  intro i hi
  have nonempty : ∃ j : J i, s ⟨i,j⟩ ≠ 0 := by
    by_contra! hn
    exact hi (by simp [project, hn])
  obtain ⟨j,hj⟩ := nonempty
  exact ⟨R i j, ⟨j,rfl⟩, (matrix_mul R s ⟨i,j⟩).symm.trans (hs ⟨i,j⟩ hj)⟩

/-- Projection gives exactly the original models, including when an option
group is empty. Every original model has a lift supported on at most one
selector per group. -/
theorem model_iff_exists_sparse_lift (R : (i : V) → J i → V → Bit) (x : V → Bit) :
    DirectedProbe.ChoiceModel (fun i => Set.range (R i)) x ↔
      ∃ s : Sigma J → Bit, DirectedProbe.Model (matrix R) s ∧ project s = x ∧
        ∀ i : V, ∀ j k : J i, s ⟨i,j⟩ ≠ 0 → s ⟨i,k⟩ ≠ 0 → j = k := by
  classical
  constructor
  · intro hx
    have active (i : V) (hi : x i ≠ 0) : ∃ j : J i, R i j ⬝ᵥ x = 0 := by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hx i hi
      exact ⟨j, hj⟩
    let s : Sigma J → Bit := fun ⟨i,j⟩ =>
      if h : x i ≠ 0 then if j = (active i h).choose then x i else 0 else 0
    have proj : project s = x := by
      funext i
      by_cases h : x i ≠ 0
      · unfold project
        rw [Finset.sum_eq_single (active i h).choose]
        · simp [s, h]
        · intro j _ hj
          simp [s, h, hj]
        · simp
      · simp [project, s, not_ne_iff.mp h]
    have sel (i : V) (j : J i) (hs : s ⟨i,j⟩ ≠ 0) :
        ∃ hi : x i ≠ 0, j = (active i hi).choose := by
      by_cases h : x i ≠ 0
      · refine ⟨h, ?_⟩
        by_contra hn
        exact hs (by simp [s,h,hn])
      · exact False.elim (hs (by simp [s,h]))
    refine ⟨s, ?_, proj, ?_⟩
    · rintro ⟨i,j⟩ hs
      obtain ⟨hi, rfl⟩ := sel i j hs
      simpa only [matrix_mul, proj] using (active i hi).choose_spec
    · intro i j k hj hk
      obtain ⟨hi, ej⟩ := sel i j hj
      obtain ⟨_, ek⟩ := sel i k hk
      exact ej.trans ek.symm
  · rintro ⟨s, hs, rfl, _⟩
    exact project_model R s hs

/-- A prescribed affine or polynomial predicate on the projection is
preserved unchanged. -/
theorem exists_model_iff (R : (i : V) → J i → V → Bit) (P : (V → Bit) → Prop) :
    (∃ x, DirectedProbe.ChoiceModel (fun i => Set.range (R i)) x ∧ P x) ↔
      ∃ s, DirectedProbe.Model (matrix R) s ∧ P (project s) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨s,hs,he,_⟩ := (model_iff_exists_sparse_lift R x).mp hx
    exact ⟨s,hs,he.symm ▸ hp⟩
  · rintro ⟨s,hs,hp⟩
    exact ⟨project s,project_model R s hs,hp⟩

/-- A single directed matrix of order the number of option occurrences
suffices for all tests, with the same row-update containment criterion. -/
theorem invariant_iff_selector_containment [DecidableEq (Sigma J)]
    (R : (i : V) → J i → V → Bit) (a : V → Bit) :
    (∀ x, DirectedProbe.ChoiceModel (fun i => Set.range (R i)) x → a ⬝ᵥ x = 0) ↔
      ∀ p, DirectedProbe.MinorSupport ((matrix R).updateRow p
        (matrix R p + fun q => a q.1)) ⊆ DirectedProbe.MinorSupport (matrix R) := by
  rw [← DirectedProbe.invariant_iff_containment]
  constructor
  · intro h s hs
    exact (dot_project a s).trans (h _ (project_model R s hs))
  · intro h x hx
    obtain ⟨s,hs,rfl,_⟩ := (model_iff_exists_sparse_lift R x).mp hx
    exact (dot_project a s).symm.trans (h s hs)

end SelectorLift
