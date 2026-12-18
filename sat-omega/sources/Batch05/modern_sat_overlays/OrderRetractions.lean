import Mathlib.Order.CompleteLattice.Basic

namespace GSD.SAT.C011

/-- Joins are internal to the represented poset; they need not be ambient joins. -/
def InternalJoin {Y : Type*} [PartialOrder Y] (s : Set Y) (z : Y) : Prop :=
  (∀ y ∈ s, y ≤ z) ∧ (∀ t, (∀ y ∈ s, y ≤ t) → z ≤ t)

/-- The image of an ambient join under a monotone retraction is an internal join.
This includes the empty join. This is an existence statement, not a solver. -/
theorem retraction_produces_internal_join {X Y : Type*} [CompleteLattice X] [PartialOrder Y]
    (e : Y → X) (he : Monotone e) (r : X → Y) (hr : Monotone r)
    (fixes : ∀ y, r (e y) = y) (s : Set Y) :
    InternalJoin s (r (sSup (e '' s))) := by
  constructor
  · intro y hy
    have hh : e y ≤ sSup (e '' s) := le_sSup ⟨y, hy, rfl⟩
    simpa only [fixes] using hr hh
  · intro t ht
    have hh : sSup (e '' s) ≤ e t := by
      apply sSup_le
      rintro _ ⟨y,hy,rfl⟩
      exact he (ht y hy)
    simpa only [fixes] using hr hh

/-- Representation theorem from C11/G6, stated for the more general ambient complete
lattice. Specialize X to a Boolean powerset and e to subtype inclusion. Classical
choice chooses existing internal joins; no efficient construction is asserted. -/
theorem retraction_iff_all_internal_joins {X Y : Type*} [CompleteLattice X] [PartialOrder Y]
    (e : Y → X) (emb : ∀ y z, e y ≤ e z ↔ y ≤ z) :
    (∃ r : X → Y, Monotone r ∧ ∀ y, r (e y) = y) ↔
      (∀ s : Set Y, ∃ z, InternalJoin s z) := by
  classical
  constructor
  · rintro ⟨r,hr,fixes⟩ s
    exact ⟨_, retraction_produces_internal_join e (fun {a b} h => (emb a b).2 h) r hr fixes s⟩
  · intro hall
    let below : X → Set Y := fun x => {y | e y ≤ x}
    let r : X → Y := fun x => Classical.choose (hall (below x))
    have spec (x : X) : InternalJoin (below x) (r x) := Classical.choose_spec (hall (below x))
    refine ⟨r, ?_, ?_⟩
    · intro x x' h
      apply (spec x).2
      intro y hy
      exact (spec x').1 y (le_trans hy h)
    · intro y
      apply le_antisymm
      · apply (spec (e y)).2
        exact fun z hz => (emb z y).1 hz
      · exact (spec (e y)).1 y le_rfl

#print axioms retraction_produces_internal_join
#print axioms retraction_iff_all_internal_joins

end GSD.SAT.C011
