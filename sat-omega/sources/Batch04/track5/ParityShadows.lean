import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace GSD.SAT.C023

variable {ι : Type*} [DecidableEq ι]

/-- Assignment = its true coordinates. A proper visible set leaves a pivot hidden. -/
def toggle (k : ι) (x : Finset ι) : Finset ι := if k ∈ x then x.erase k else insert k x

theorem toggle_twice (k : ι) (x : Finset ι) : toggle k (toggle k x) = x := by
  by_cases hk : k ∈ x <;> simp [toggle,hk]

theorem hidden_pivot_preserves_shadow (J x : Finset ι) (k : ι) (hk : k ∉ J) :
    toggle k x ∩ J = x ∩ J := by
  ext i
  by_cases hik : i = k
  · subst i
    simp [hk]
  · by_cases hx : k ∈ x <;> simp [toggle,hx,hik,Ne.symm hik]

theorem toggle_changes_parity (k : ι) (x : Finset ι) :
    (toggle k x).card % 2 = 1 - x.card % 2 := by
  by_cases hk : k ∈ x
  · simp only [toggle,if_pos hk]
    have h := Finset.card_erase_add_one hk
    omega
  · simp only [toggle,if_neg hk,Finset.card_insert_of_not_mem hk]
    omega

def VisibleFiber (J p : Finset ι) (b : Nat) := {x : Finset ι // x ∩ J = p ∩ J ∧ x.card % 2 = b}

/-- Explicit bijection for every projected pattern and every hidden pivot.
In particular proper projections of the even/odd cosets have equal multiplicities. -/
def shadowEquiv (J p : Finset ι) (k : ι) (hk : k ∉ J) :
    VisibleFiber J p 0 ≃ VisibleFiber J p 1 where
  toFun x := ⟨toggle k x.1, (hidden_pivot_preserves_shadow J _ k hk).trans x.2.1,
                by rw [toggle_changes_parity, x.2.2]⟩
  invFun x := ⟨toggle k x.1, (hidden_pivot_preserves_shadow J _ k hk).trans x.2.1,
                by rw [toggle_changes_parity, x.2.2]⟩
  left_inv x := Subtype.ext (toggle_twice _ _)
  right_inv x := Subtype.ext (toggle_twice _ _)

theorem same_projected_counts [Fintype ι] (J p : Finset ι) (k : ι) (hk : k ∉ J) :
    Nat.card (VisibleFiber J p 0) = Nat.card (VisibleFiber J p 1) :=
  Nat.card_congr (shadowEquiv J p k hk)

theorem every_pattern_extends (J p : Finset ι) (k : ι) (hk : k ∉ J) :
    Nonempty (VisibleFiber J p 0) ∧ Nonempty (VisibleFiber J p 1) := by
  let e := shadowEquiv J p k hk
  by_cases even : p.card % 2 = 0
  · let x : VisibleFiber J p 0 := ⟨p,rfl,even⟩
    exact ⟨⟨x⟩,⟨e x⟩⟩
  · have odd : p.card % 2 = 1 := by omega
    let x : VisibleFiber J p 1 := ⟨p,rfl,odd⟩
    exact ⟨⟨e.symm x⟩,⟨x⟩⟩

/-- Local equations on shared/private inputs; equality of both private witnesses is
the seam. With identical left/right parity function the second phase must be zero. -/
theorem shared_seam_accepts_iff_zero (delta : Nat) :
    (∃ a b c : Finset ι, (a.card + b.card) % 2 = 0 ∧
      (a.card + c.card) % 2 = delta ∧ b = c) ↔ delta = 0 := by
  constructor
  · rintro ⟨a,b,c,ha,hc,rfl⟩
    exact hc.symm.trans ha
  · rintro rfl
    exact ⟨∅,∅,∅,rfl,rfl,rfl⟩

#print axioms toggle_twice
#print axioms hidden_pivot_preserves_shadow
#print axioms toggle_changes_parity
#print axioms shadowEquiv
#print axioms same_projected_counts
#print axioms every_pattern_extends
#print axioms shared_seam_accepts_iff_zero

end GSD.SAT.C023
