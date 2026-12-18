import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace SAT.B12.IntervalHoles

/-- Four marked integers in an interval, not a search procedure. -/
def marks (a : ℕ) : Finset ℕ := {0, a, a + 1, 2 * a + 1}
def holes (a : ℕ) : Finset ℕ := Finset.range (2 * a + 2) \ marks a

/-- Exact omitted-integer count for the sealed report's four-point image. -/
theorem exact_missing (a : ℕ) (ha : 2 ≤ a) :
    (holes a).card = 2 * a - 2 := by
  have hin : marks a ⊆ Finset.range (2 * a + 2) := by
    intro x hx
    simp only [marks, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with h | h | h | h <;> omega
  have h0 : 0 ∉ ({a, a+1, 2*a+1} : Finset ℕ) := by
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> first | omega | (rcases hx with hx | hx <;> first | contradiction | omega)
  have h1 : a ∉ ({a+1, 2*a+1} : Finset ℕ) := by
    intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> first | omega | (rcases hx with hx | hx <;> first | contradiction | omega)
  have h2 : a+1 ∉ ({2*a+1} : Finset ℕ) := by
    intro hx
    have hh := Finset.mem_singleton.mp hx
    omega
  have hm : (marks a).card = 4 := by
    simp [marks, h0, h1, h2]
  have h := Finset.card_sdiff_add_card_eq_card hin
  rw [hm, Finset.card_range] at h
  unfold holes
  omega

/-- These finite gaps have no universal upper bound in this family. -/
theorem arbitrarily_many_missing (n : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ n < (holes a).card := by
  refine ⟨n+2, by omega, ?_⟩
  rw [exact_missing _ (by omega)]
  omega

end SAT.B12.IntervalHoles
