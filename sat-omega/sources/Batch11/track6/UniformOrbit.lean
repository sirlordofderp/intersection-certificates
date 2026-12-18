import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

namespace SAT.B11.UniformOrbit
open BigOperators
/-- An invariant point-weight on a single transitive orbit must be constant. -/
theorem invariant_weight_constant {X G W : Type} (act : G → X → X) (w : X → W)
    (trans : ∀ x y, ∃ g, act g x = y)
    (inv : ∀ g x, w (act g x) = w x) (x y : X) : w x = w y := by
  obtain ⟨g,h⟩ := trans x y
  exact (inv g x).symm.trans (congrArg w h)

/-- Finite nonempty transitive orbit: any normalized invariant rational point
weights coincide with the uniform distribution; no running-time claim. -/
theorem normalized_weight_unique {X G : Type} [Fintype X] [Nonempty X]
    (act : G → X → X) (w : X → ℚ)
    (trans : ∀ x y, ∃ g, act g x = y)
    (inv : ∀ g x, w (act g x) = w x) (hn : (∑ x, w x) = 1) (x : X) :
    w x = 1 / (Fintype.card X : ℚ) := by
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ y : X, w x) = 1 := by
    calc
      _ = ∑ y : X, w y := Finset.sum_congr rfl (fun y _ => invariant_weight_constant act w trans inv x y)
      _ = 1 := hn
  apply (eq_div_iff hc).2
  simpa [mul_comm] using he

theorem uniform_normalized {X : Type} [Fintype X] [Nonempty X] :
    (∑ _ : X, 1 / (Fintype.card X : ℚ)) = 1 := by
  have hc : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hc]
end SAT.B11.UniformOrbit
