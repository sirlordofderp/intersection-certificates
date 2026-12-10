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

end TailCover
