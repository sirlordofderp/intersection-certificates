import FullSpanTarget

namespace LocalSelector

open Finset

/-- In the incidence representation of a bounded-degree polynomial on closed
models, each monomial contributes at the least model containing its support.
Testing the distinct anchors detects every nonzero combination. -/
theorem anchor_samples_complete {I K : Type*} [DecidableEq I] [AddCommGroup K]
    (anchors : Finset (Finset I)) (weight : Finset I → K)
    (sample : ∀ t ∈ anchors, (∑ u ∈ anchors.filter (· ⊆ t), weight u) = 0)
    (x : Finset I) : (∑ u ∈ anchors.filter (· ⊆ x), weight u) = 0 := by
  classical
  have vanish : ∀ t : Finset I, t ∈ anchors → weight t = 0 := by
    intro t
    induction t using Finset.strongInduction with
    | H t ih =>
      intro ht
      let a := anchors.filter (· ⊆ t)
      have mem : t ∈ a := mem_filter.mpr ⟨ht, Subset.rfl⟩
      have rest : ∑ u ∈ a.erase t, weight u = 0 := by
        apply sum_eq_zero
        intro u hu
        obtain ⟨hne, hin⟩ := mem_erase.mp hu
        obtain ⟨ha, hs⟩ := mem_filter.mp hin
        exact ih u (ssubset_of_subset_of_ne hs hne) ha
      have e := sum_erase_add a weight mem
      rw [rest, zero_add] at e
      exact e.trans (sample t ht)
  exact sum_eq_zero fun t ht => vanish t (mem_filter.mp ht).1

/-- A bit choice preserves all extendible contexts exactly when it agrees
with both labels on the contexts having only one possible label. -/
theorem forced_labels_iff {X : Type*} (valid : X → Bool → Prop) (f : X → Bool) :
    (∀ x, (∃ b, valid x b) → valid x (f x)) ↔
    ∀ x b, valid x b → ¬ valid x (!b) → f x = b := by
  constructor
  · intro h x b hb hn
    have hf := h x ⟨b,hb⟩
    cases b <;> cases he : f x <;> simp_all
  · intro h x ⟨b,hb⟩
    by_cases hn : valid x (!b)
    · cases b <;> cases he : f x <;> simp_all
    · rw [h x b hb hn]
      exact hb

/-- On the two coordinate axes an adequate selector takes opposite labels on
all noncentral points. Functions determined at the center by their punctured
axis restrictions therefore cannot be adequate on both axes. -/
theorem axes_incompatible {I K : Type*} [DecidableEq I] [AddCommGroup K]
    (s : Finset I) (a b : Finset I → K) (c : K) (hc : c ≠ 0)
    (topA : a s = 0) (topB : b s = 0)
    (left : ∀ t ⊂ s, FullSpanTarget.eval a t = 0)
    (right : ∀ t ⊂ s, FullSpanTarget.eval b t = 0)
    (meet : FullSpanTarget.eval a s + c = FullSpanTarget.eval b s) : False := by
  have ha : FullSpanTarget.eval a s = 0 := QuadraticWitness.missing_corner s a topA left
  have hb : FullSpanTarget.eval b s = 0 := QuadraticWitness.missing_corner s b topB right
  exact hc (by simpa [ha,hb] using meet)

end LocalSelector
