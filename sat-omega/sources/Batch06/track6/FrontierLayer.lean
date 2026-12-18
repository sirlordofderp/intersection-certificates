import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

namespace SATOmega.C47.FrontierLayer

-- A suffix is represented by its support. Accepted suffix supports are
-- exactly singletons of selected prefix coordinates.
def accepts {n : Nat} (s q : Finset (Fin n)) : Prop :=
  ∃ i ∈ s, q = {i}

theorem contains_iff {n : Nat} (s t : Finset (Fin n)) :
    (∀ q, accepts s q → accepts t q) ↔ s ⊆ t := by
  constructor
  · intro hall i hi
    obtain ⟨j,hj,he⟩ := hall {i} ⟨i,hi,rfl⟩
    have hij : i=j := Finset.singleton_inj.mp he
    exact hij.symm ▸ hj
  · rintro sub q ⟨i,hi,eq⟩
    exact ⟨i,sub hi,eq⟩

def layer (n : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard (n/2)

theorem no_distinct_dominance {n : Nat} (s t : ↥(layer n)) :
    (∀ q, accepts s.val q → accepts t.val q) ↔ s=t := by
  have hs := (Finset.mem_powersetCard.mp s.property).2
  have ht := (Finset.mem_powersetCard.mp t.property).2
  constructor
  · intro h
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le ((contains_iff _ _).1 h) (by omega)
  · rintro rfl q h
    exact h

theorem layer_count (n : Nat) : (layer n).card = n.choose (n/2) := by
  simp [layer, Finset.card_powersetCard]

theorem count_lower (n : Nat) : 2^n ≤ (n+1)*(layer n).card := by
  rw [layer_count]
  calc
    2^n = (Finset.range (n+1)).sum (fun j => n.choose j) := (Nat.sum_range_choose n).symm
    _ ≤ (Finset.range (n+1)).sum (fun _ => n.choose (n/2)) :=
      Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j n)
    _ = (n+1)*n.choose (n/2) := by simp

theorem exact_key_lower {K : Type} [Fintype K] (n : Nat)
    (key : ↥(layer n) → K)
    (sound : ∀ s t, key s = key t → ∀ q, accepts s.val q ↔ accepts t.val q) :
    n.choose (n/2) ≤ Fintype.card K := by
  have hinj : Function.Injective key :=
    fun s t he => (no_distinct_dominance s t).1 (fun q h => (sound s t he q).1 h)
  have h := Fintype.card_le_of_injective key hinj
  simpa [layer_count] using h

end SATOmega.C47.FrontierLayer
