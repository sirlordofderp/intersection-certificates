import Mathlib.Tactic

namespace SAT.B18.CountHullGap

/- Work in the one red-count coordinate on the fixed total-count line.
   The archived support {0,m,m+1} is an input (its derivation is B02).
   These are hull properties of three integers, not search algorithms. -/
def Supported (m k : ℤ) : Prop := k = 0 ∨ k = m ∨ k = m + 1

/-- Integer span of differences from the supported origin. -/
def InLattice (m k : ℤ) : Prop := ∃ a b : ℤ, k = a * m + b * (m + 1)

/-- Convex combinations of all three displayed values, in the red-count coordinate. -/
def InHull (m x : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a * 0 + b * m + c * (m + 1)

theorem full_difference_lattice (m k : ℤ) : InLattice m k := by
  exact ⟨-k, k, by ring⟩

theorem exact_convex_interval (m x : ℝ) (hm : 0 ≤ m) :
    InHull m x ↔ 0 ≤ x ∧ x ≤ m + 1 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hs,rfl⟩
    constructor
    · positivity
    · nlinarith [mul_nonneg ha (show 0 ≤ m + 1 by linarith), congrArg (fun t : ℝ => t * (m + 1)) hs]
  · rintro ⟨hx,hxm⟩
    have hp : 0 < m + 1 := by linarith
    exact ⟨(m+1-x)/(m+1), 0, x/(m+1), div_nonneg (sub_nonneg.mpr hxm) hp.le,
      le_rfl, div_nonneg hx hp.le, by field_simp <;> ring, by field_simp <;> ring⟩

theorem quota_one_in_both_hulls_not_support (m : ℤ) (hm : 2 ≤ m) :
    InLattice m 1 ∧ InHull (m : ℝ) 1 ∧ ¬ Supported m 1 := by
  have hr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨full_difference_lattice _ _, (exact_convex_interval _ _ (by linarith)).2 ⟨by norm_num, by linarith⟩,
    by unfold Supported; omega⟩

end SAT.B18.CountHullGap
