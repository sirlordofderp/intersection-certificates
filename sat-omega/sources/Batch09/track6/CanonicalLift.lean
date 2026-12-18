import Mathlib.Data.Fintype.Card
namespace SATOmega.C44.CanonicalLift

-- The formula guarded by its first private bit; F stands for its model predicate.
def Allowed {X : Type} (F : X → Prop) (b : Bool) (x : X) : Prop := b = true ∨ F x

-- Any lexicographic minimum under an order putting b first has this property.
def FirstBit {X : Type} (F : X → Prop) (b : Bool) : Prop :=
  (∃ x, Allowed F b x) ∧ (b = true → ¬ ∃ x, Allowed F false x)

theorem trivial_lift {X : Type} (F : X → Prop) (x : X) : Allowed F true x := Or.inl rfl

theorem zero_fibre {X : Type} (F : X → Prop) (x : X) : Allowed F false x ↔ F x := by
  simp [Allowed]

theorem zero_iff {X : Type} (F : X → Prop) : FirstBit F false ↔ ∃ x, F x := by
  simp [FirstBit, zero_fibre]

theorem one_iff {X : Type} [Nonempty X] (F : X → Prop) : FirstBit F true ↔ ¬ ∃ x, F x := by
  classical
  constructor
  · intro h e
    obtain ⟨x,hx⟩ := e
    exact h.2 rfl ⟨x,(zero_fibre F x).2 hx⟩
  · intro h
    refine ⟨⟨Classical.choice (inferInstance : Nonempty X), Or.inl rfl⟩, ?_⟩
    intro _ e
    obtain ⟨x,hx⟩ := e
    exact h ⟨x,(zero_fibre F x).1 hx⟩

end SATOmega.C44.CanonicalLift
