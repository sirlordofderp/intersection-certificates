import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace GSD.B05.Tagged

/-- Three named bits, with e1=1, e2=2 and e3=4. -/
abbrev Tag := Fin 8
def flip (x d : Tag) : Tag := ((BitVec.ofNat 3 x.val) ^^^ (BitVec.ofNat 3 d.val)).toFin
def s₀ : Finset Tag := {0,1,2,4}
def s₁ : Finset Tag := {0,1,2,5}
def Translate (s t : Finset Tag) (d : Tag) := ∀ x : Tag, x ∈ s ↔ (flip x d) ∈ t

theorem both_size_four : s₀.card = 4 ∧ s₁.card = 4 := by decide
theorem no_translation : ∀ d : Tag, ¬ Translate s₀ s₁ d := by
  unfold Translate
  decide
theorem trivial_periods : ∀ d : Tag, (Translate s₀ s₀ d ↔ d = 0) ∧
    (Translate s₁ s₁ d ↔ d = 0) := by
  unfold Translate
  decide

#print axioms both_size_four
#print axioms no_translation
#print axioms trivial_periods
end GSD.B05.Tagged
