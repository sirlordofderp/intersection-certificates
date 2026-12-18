import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

namespace SATOmega.C42.ProvenancePairs

-- Membership p i b denotes presence of the b-labelled premise in pair i.
def Covers {I : Type} (p : I → Bool → Prop) : Prop := ∀ i, ∃ b, p i b

-- d is the truth value of each Horn head. A model fires each supplied
-- premise's implication and satisfies the one denial of all heads.
def HasHeadModel {I : Type} (p : I → Bool → Prop) : Prop :=
  ∃ d : I → Prop, (∀ i b, p i b → d i) ∧ ¬ (∀ i, d i)

theorem conflict_iff_covers {I : Type} (p : I → Bool → Prop) :
    ¬ HasHeadModel p ↔ Covers p := by
  classical
  constructor
  · intro h i
    by_contra hi
    exact h ⟨fun j => ∃ b, p j b, fun j b hb => ⟨b,hb⟩, fun hd => hi (hd i)⟩
  · rintro hall ⟨d, himp, hdeny⟩
    apply hdeny
    intro i
    obtain ⟨b,hb⟩ := hall i
    exact himp i b hb

def Minimal {I : Type} (p : I → Bool → Prop) : Prop :=
  Covers p ∧ ∀ t : I → Bool → Prop, (∀ i b, t i b → p i b) →
    Covers t → ∀ i b, p i b → t i b

def fiber {I : Type} (f : I → Bool) (i : I) (b : Bool) : Prop := b = f i

theorem fiber_minimal {I : Type} (f : I → Bool) : Minimal (fiber f) := by
  constructor
  · exact fun i => ⟨f i, rfl⟩
  · intro t ht hc i b hb
    obtain ⟨c, htc⟩ := hc i
    have eq₁ : c = f i := ht i c htc
    have eq₂ : b = f i := hb
    exact (eq₁.trans eq₂.symm) ▸ htc

noncomputable def readPair {I : Type} (p : {p : I → Bool → Prop // Minimal p}) :
    I → Bool := fun i => Classical.choose (p.property.1 i)

theorem exact_support {I : Type} (p : {p : I → Bool → Prop // Minimal p}) :
    fiber (readPair p) = p.val := by
  funext i b
  apply propext
  have hsub : ∀ j c, fiber (readPair p) j c → p.val j c := by
    intro j c hc
    change c = readPair p j at hc
    rw [hc]
    exact Classical.choose_spec (p.property.1 j)
  exact ⟨hsub i b, p.property.2 (fiber (readPair p)) hsub (fiber_minimal _).1 i b⟩

noncomputable def supportEquiv (I : Type) :
    {p : I → Bool → Prop // Minimal p} ≃ (I → Bool) where
  toFun := readPair
  invFun f := ⟨fiber f, fiber_minimal f⟩
  left_inv p := Subtype.ext (exact_support p)
  right_inv f := by
    funext i
    exact Classical.choose_spec ((fiber_minimal f).1 i)

theorem count_exact (n : Nat) :
    Nat.card {p : Fin n → Bool → Prop // Minimal p} = 2^n := by
  rw [Nat.card_congr (supportEquiv (Fin n)), Nat.card_eq_fintype_card]
  simp

end SATOmega.C42.ProvenancePairs
