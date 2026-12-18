import Mathlib.Data.Fintype.Prod

namespace SAT.B08.DroppedSection
abbrev V := Bool × Bool × Bool
abbrev Y := Bool × Bool
def F (v : V) : Y := (v.1 && v.2.1, v.2.2)
def target : Y := (false,true)
def proj (v : V) : Y := (v.1,v.2.1)
def section0 (p : Y) : V := (p.1,p.2,false)

theorem original_reaches_target : F (false,false,true) = target := rfl

theorem section_right_inverse : ∀ p, proj (section0 p) = p := by decide

theorem section_misses_target : ∀ p, F (section0 p) ≠ target := by decide

theorem output_not_fiber_constant :
    ∃ a b, proj a = proj b ∧ F a ≠ F b := by decide

end SAT.B08.DroppedSection
