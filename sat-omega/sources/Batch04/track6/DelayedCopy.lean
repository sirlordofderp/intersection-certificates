import Mathlib.Data.Fintype.Card

namespace SATOmega.C60.Copy

-- W is a complete first-half word. Q is the entire observable midpoint state.
-- Once the suffix input is fixed, successful output must equal the prefix.
def Success {W Q : Type} (save : W → Q) (replay : Q → W) :=
  {x : W // replay (save x) = x}

theorem success_injective {W Q : Type} (save : W → Q) (replay : Q → W) :
    Function.Injective (fun x : Success save replay => save x.val) := by
  intro x y h
  apply Subtype.ext
  exact x.property.symm.trans ((congrArg replay h).trans y.property)

theorem successes_le_states {W Q : Type} [Fintype W] [Fintype Q]
    (save : W → Q) (replay : Q → W) [Fintype (Success save replay)] :
    Fintype.card (Success save replay) ≤ Fintype.card Q :=
  Fintype.card_le_of_injective _ (success_injective save replay)

theorem all_prefixes_need_states (n : Nat) {Q : Type} [Fintype Q]
    (save : Fin (2^n) → Q) (replay : Q → Fin (2^n))
    (h : ∀ x, replay (save x) = x) : 2^n ≤ Fintype.card Q := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective save (Function.LeftInverse.injective h)

end SATOmega.C60.Copy

#print axioms SATOmega.C60.Copy.success_injective
#print axioms SATOmega.C60.Copy.successes_le_states
#print axioms SATOmega.C60.Copy.all_prefixes_need_states
