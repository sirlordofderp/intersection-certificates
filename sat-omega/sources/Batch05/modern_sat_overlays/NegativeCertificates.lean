import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Basic

namespace SATOmega.C54.MembershipOnly

-- Q contains the distinct membership queries on the all-negative branch;
-- R is the output survivor set on that branch. No syntax or other oracle.
theorem uncovered_singleton {X : Type} [Fintype X] [DecidableEq X]
    (Q R : Finset X) (h : Q.card + R.card < Fintype.card X) :
    ∃ u : X, u ∉ Q ∧ u ∉ R := by
  classical
  by_contra hn
  have cover : (Finset.univ : Finset X) ⊆ Q ∪ R := by
    intro u _
    by_cases hq : u ∈ Q
    · exact Finset.mem_union_left R hq
    · apply Finset.mem_union_right Q
      by_contra hr
      exact hn ⟨u, hq, hr⟩
  have hl := Finset.card_le_card cover
  have hu := Finset.card_union_le Q R
  simp only [Finset.card_univ] at hl
  omega

theorem negative_transcript_preserves_only_covered {X : Type} [DecidableEq X]
    (Q R : Finset X) (u : X) (hq : u ∉ Q) (hr : u ∉ R) :
    (∀ x ∈ Q, x ∉ ({u} : Finset X)) ∧
    ({u} : Finset X).Nonempty ∧ ¬ (({u} : Finset X) ∩ R).Nonempty := by
  constructor
  · intro x hx he
    exact hq ((Finset.mem_singleton.mp he) ▸ hx)
  constructor
  · exact ⟨u, Finset.mem_singleton_self u⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hu,hxr⟩ := Finset.mem_inter.mp hx
    exact hr ((Finset.mem_singleton.mp hu) ▸ hxr)
end SATOmega.C54.MembershipOnly

namespace SATOmega.C63.SwitchQuota

def red (a : Nat) (x y : Bool) : Nat :=
  (if x then a else 0) + (if y then a+1 else 0)

theorem quota_image (a r : Nat) :
    (∃ x y : Bool, red a x y = r) ↔
    r = 0 ∨ r = a ∨ r = a+1 ∨ r = 2*a+1 := by
  constructor
  · rintro ⟨x,y,h⟩
    cases x <;> cases y <;> simp [red] at h <;> omega
  · rintro (h|h|h|h)
    · exact ⟨false,false, by simp [red,h]⟩
    · exact ⟨true,false, by simp [red,h]⟩
    · exact ⟨false,true, by simp [red,h]⟩
    · exact ⟨true,true, by simp [red,h]; omega⟩

theorem interior_lattice_gap (a : Nat) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < 2*a+1 ∧
    (red a false true : Int) - (red a true false : Int) = 1 ∧
    ¬ ∃ x y : Bool, red a x y = 1 := by
  have gap : ¬ ∃ x y : Bool, red a x y = 1 := by
    rw [quota_image]
    omega
  refine ⟨by decide, by omega, ?_, gap⟩
  simp [red]; omega
end SATOmega.C63.SwitchQuota

namespace SATOmega.C72.HistogramEquality

-- On two paired Boolean coordinates an affine polynomial has these four
-- corner values.  This is the m=2 restricted affine obstruction only.
theorem three_vanishing_corners {K : Type} [AddCommGroup K]
    (z a b : K) (ha : z+a = 0) (hb : z+b = 0) (hab : z+a+b = 0) :
    z = 0 := by
  rw [ha, zero_add] at hab
  simpa [hab] using hb

theorem point_indicator_not_affine {K : Type} [AddCommGroup K] (nonzero : K)
    (h : nonzero ≠ 0) :
    ¬ ∃ a b : K, nonzero+a = 0 ∧ nonzero+b = 0 ∧ nonzero+a+b = 0 := by
  rintro ⟨a,b,ha,hb,hab⟩
  exact h (three_vanishing_corners nonzero a b ha hb hab)
end SATOmega.C72.HistogramEquality
