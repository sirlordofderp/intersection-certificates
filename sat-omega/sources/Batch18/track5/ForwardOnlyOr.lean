/- Local logical obstruction, not a model of a search procedure. -/
namespace SAT.B18.ForwardOnlyOr

/-- The two forward implications for an OR output. -/
def Forward (x y z : Bool) : Prop :=
  (x = true → z = true) ∧ (y = true → z = true)

/-- Truth-table semantics of the specified local relation. -/
def Exact (x y z : Bool) : Prop := z = (x || y)

theorem exact_implies_forward (x y z : Bool) :
    Exact x y z → Forward x y z := by
  cases x <;> cases y <;> cases z <;> simp [Exact, Forward]

/-- Every spurious triple has the same ungrounded positive output,
and that triple actually passes the two forward implications. -/
theorem surplus_iff (x y z : Bool) :
    (Forward x y z ∧ ¬ Exact x y z) ↔
    (x = false ∧ y = false ∧ z = true) := by
  cases x <;> cases y <;> cases z <;> simp [Exact, Forward]

end SAT.B18.ForwardOnlyOr
