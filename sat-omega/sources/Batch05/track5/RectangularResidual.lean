import Init

namespace GSD.B05.RectResidual

/-- The archival rectangular column A=(1,0)^t over Boolean F2. -/
def A (x : Bool) : Bool × Bool := (x,false)
def M (y : Bool × Bool) : Bool := y.1
def b : Bool × Bool := (false,true)

theorem left_inverse (x : Bool) : M (A x) = x := rfl
theorem projected_pivot (x : Bool) : M (A x) = M b ↔ x = false := Iff.rfl
theorem lifted_pivot_fails : A (M b) ≠ b := by decide
theorem incompatible_rhs : ¬ ∃ x, A x = b := by
  rintro ⟨x,h⟩
  have hh : false = true := congrArg Prod.snd h
  cases hh

#print axioms left_inverse
#print axioms projected_pivot
#print axioms lifted_pivot_fails
#print axioms incompatible_rhs
end GSD.B05.RectResidual
