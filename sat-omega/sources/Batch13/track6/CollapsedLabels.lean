import Lean

namespace SAT.B13.CollapsedLabels

-- C73 G6 line 6, one fixed context: p is an already given truth value.
-- Feasibility, quantification over contexts, and algorithm design are NOT modeled.
def label (a b : Bool) : Bool := a && b
def value (p a b : Bool) : Bool := (!a || b) || p
def ConstantOnClasses (p : Bool) : Prop :=
  ∀ a b c d : Bool, label a b = label c d → value p a b = value p c d

theorem only_exception (p a b : Bool) :
    value p a b = false ↔ p = false ∧ a = true ∧ b = false := by
  cases p <;> cases a <;> cases b <;> decide

theorem constant_iff_context_true (p : Bool) : ConstantOnClasses p ↔ p = true := by
  constructor
  · intro h
    have t := h false false true false rfl
    cases p <;> first | rfl | cases t
  · intro h
    subst p
    intro a b c d _
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem no_label_readout_at_false : ¬ ∃ f : Bool → Bool,
    ∀ a b, f (label a b) = value false a b := by
  rintro ⟨f, h⟩
  have x := h false false
  have y := h true false
  have t : true = false := x.symm.trans y
  cases t

end SAT.B13.CollapsedLabels
