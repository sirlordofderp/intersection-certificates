import Mathlib.Data.Fintype.Basic
/- C53 G6: local orientation compatibility and the three-element order obstruction. -/
namespace SAT.B10.TriangleOrders

/-- x,y,z encode whether a<b, b<c, c<a. Ranks are exactly three distinct positions. -/
def realizable (x y z : Bool) : Prop :=
  ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    decide (a < b) = x ∧ decide (b < c) = y ∧ decide (c < a) = z

theorem no_cycle (x : Bool) : ¬ realizable x x x := by
  cases x <;> simp [realizable, Fin.exists_fin_succ]

theorem all_acyclic : ∀ x y z : Bool, realizable x y z ↔ ¬ (x = y ∧ y = z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> simp [realizable, Fin.exists_fin_succ]

/-- The coordinatewise minimum of two distinct labelled diagonal rows selects
one row iff their two coordinate choices are the same. A third distinct anchor
cannot equal a mixed row (the anchor uses value 2 on each coordinate). -/
def choice (x : Bool) : Fin 3 := if x then 0 else 1
def admitted (a b : Fin 3) : Prop :=
  (a=0 ∧ b=0) ∨ (a=1 ∧ b=1) ∨ (a=2 ∧ b=2)

theorem aligned : ∀ x y : Bool, admitted (choice x) (choice y) ↔ x = y := by
  intro x y; cases x <;> cases y <;> simp [admitted, choice]

end SAT.B10.TriangleOrders
