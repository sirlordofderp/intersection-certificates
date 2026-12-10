import LocalSelector

namespace TailCover

/-- Existentially eliminating a shared pivot replaces its two families of
tails by the complete set of opposite-sign pair conditions. -/
theorem cross_pairs {I J : Type*} (p : I → Prop) (q : J → Prop) :
    ((∀ i, p i) ∨ (∀ j, q j)) ↔ (∀ i j, p i ∨ q j) := by
  classical
  constructor
  · rintro (h|h) i j
    · exact Or.inl (h i)
    · exact Or.inr (h j)
  · intro h
    by_cases all : ∀ i, p i
    · exact Or.inl all
    · obtain ⟨i,hi⟩ := not_forall.mp all
      exact Or.inr (fun j => (h i j).resolve_left hi)

/-- When all pairwise compatible requirements extend together, the binary
cover problem and the original model-existence problem agree. The empty and
singleton cases are included by the explicit extension hypothesis. -/
theorem pairwise_cover_iff {X V : Type*} (base : X → Prop)
    (tail : V → X → Prop) (edge : V → V → Prop)
    (extend : ∀ c : V → Prop,
      (∀ u v, c u → c v → ∃ x, base x ∧ tail u x ∧ tail v x) →
      ∃ x, base x ∧ ∀ v, c v → tail v x) :
    (∃ x, base x ∧ ∀ u v, edge u v → tail u x ∨ tail v x) ↔
      ∃ c : V → Prop, (∀ u v, edge u v → c u ∨ c v) ∧
        ∀ u v, c u → c v → ∃ x, base x ∧ tail u x ∧ tail v x := by
  constructor
  · rintro ⟨x,hb,he⟩
    exact ⟨fun v => tail v x, he, fun _ _ hu hv => ⟨x,hb,hu,hv⟩⟩
  · rintro ⟨c,hit,compat⟩
    obtain ⟨x,hb,ht⟩ := extend c compat
    exact ⟨x,hb,fun u v e => (hit u v e).elim (fun h => Or.inl (ht u h))
      (fun h => Or.inr (ht v h))⟩

/-- A linear law among any number of features expressed by incidence with
feasible closures transfers from the anchor models to all model supports.
The constant feature can be included by giving the empty anchor weight one. -/
theorem joint_law_transfer {I J K : Type*} [DecidableEq I] [Ring K]
    (anchors : Finset (Finset I)) (features : Finset J)
    (c : J → K) (w : J → Finset I → K)
    (sample : ∀ t ∈ anchors, (∑ j ∈ features, c j *
      ∑ u ∈ anchors.filter (· ⊆ t), w j u) = 0)
    (x : Finset I) : (∑ j ∈ features, c j *
      ∑ u ∈ anchors.filter (· ⊆ x), w j u) = 0 := by
  classical
  have swap (t : Finset I) : (∑ j ∈ features, c j *
      ∑ u ∈ anchors.filter (· ⊆ t), w j u) =
      ∑ u ∈ anchors.filter (· ⊆ t), ∑ j ∈ features, c j * w j u := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [swap]
  apply LocalSelector.anchor_samples_complete
  intro t ht
  rw [← swap]
  exact sample t ht

end TailCover
