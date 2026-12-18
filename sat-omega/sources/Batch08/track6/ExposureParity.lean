import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace SATOmega.C62.ExposureParity

-- Vertices not exposed are in bijection with endpoint slots of matching edges.
-- This is necessary for matchings on any graph and does not assert adjacency.
def Paired (N t : Nat) : Prop := ∃ e : Nat, N = t + 2*e

theorem from_endpoint_pairing {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (T : Finset V) (enc : {x : V // x ∈ Finset.univ \ T} ≃ E × Bool) :
    Paired (Fintype.card V) T.card := by
  have h := Fintype.card_congr enc
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at h
  have d := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  rw [Finset.card_univ] at d
  exact ⟨Fintype.card E,by omega⟩

theorem same_parity {n a b : Nat} (ha : Paired n a) (hb : Paired n b) : a % 2 = b % 2 := by
  obtain ⟨e,h⟩ := ha
  obtain ⟨f,j⟩ := hb
  omega

theorem triple_switch_impossible (n : Nat) : ¬(Paired n 0 ∧ Paired n 3) := by
  rintro ⟨ha,hb⟩
  have := same_parity ha hb
  contradiction

-- Only the numerical consequence of a valid complementary exchange is asserted.
theorem budget_exchange {a b u v budget : Int} (ha : a ≤ budget) (hb : b ≤ budget)
    (hc : u + v = a + b) : u ≤ budget ∨ v ≤ budget := by omega

end SATOmega.C62.ExposureParity
