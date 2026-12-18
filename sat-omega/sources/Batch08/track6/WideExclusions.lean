import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace SATOmega.C43.WideExclusions
open BigOperators

-- A fixed pin pattern after reindexing its free coordinates by Fin d.
def Slice (P : Type) (d : Nat) (p : P → Bool) :=
  {w : (P → Bool) × (Fin d → Bool) // w.1 = p}

def forget (P : Type) (d : Nat) (p : P → Bool) : Slice P d p ≃ (Fin d → Bool) where
  toFun w := w.val.2
  invFun v := ⟨(p,v),rfl⟩
  left_inv := by rintro ⟨⟨x,y⟩,h⟩; cases h; rfl
  right_inv := fun _ => rfl

theorem exclusion_card (P : Type) (d : Nat) (p : P → Bool) [Fintype (Slice P d p)] :
    Fintype.card (Slice P d p) = 2^d := by
  rw [Fintype.card_congr (forget P d p), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

-- No disjointness required. Duplicate occurrences may be assigned different indices.
theorem cover_bound {A I : Type} [DecidableEq A] [Fintype A]
    (zero : A) (ids : Finset I) (blocked : I → Finset A) (cap : Nat)
    (small : ∀ i ∈ ids, (blocked i).card ≤ cap)
    (covers : ∀ x, x ≠ zero → ∃ i ∈ ids, x ∈ blocked i) :
    Fintype.card A - 1 ≤ ids.card * cap := by
  classical
  have sub : (Finset.univ.erase zero) ⊆ ids.biUnion blocked := by
    intro a ha
    exact Finset.mem_biUnion.mpr (covers a (Finset.mem_erase.mp ha).1)
  have bound : ∀ u : Finset I, (∀ i ∈ u, (blocked i).card ≤ cap) →
      (∑ i ∈ u, (blocked i).card) ≤ ∑ _i ∈ u, cap := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
      intro hu
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (hu a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi)))
  calc
    Fintype.card A - 1 = (Finset.univ.erase zero).card := by simp
    _ ≤ (ids.biUnion blocked).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ ids, (blocked i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ ids, cap := bound ids small
    _ = ids.card * cap := by simp

theorem cube_lower {I : Type} (n c : Nat)
    (zero : Fin n → Bool) (ids : Finset I) (blocked : I → Finset (Fin n → Bool))
    (small : ∀ i ∈ ids, (blocked i).card ≤ 2^c)
    (covers : ∀ x, x ≠ zero → ∃ i ∈ ids, x ∈ blocked i) :
    2^n - 1 ≤ ids.card * 2^c := by
  have h := cover_bound zero ids blocked (2^c) small covers
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h

end SATOmega.C43.WideExclusions
