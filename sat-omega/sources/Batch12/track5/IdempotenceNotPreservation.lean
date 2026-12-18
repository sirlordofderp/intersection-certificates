import Mathlib.Tactic.Basic
namespace SAT.B12.IdempotenceNotPreservation

-- Fixed environmental flags; the source of these flags is deliberately opaque.
def step (p q : Bool) (s : Bool × Bool) : Bool × Bool :=
  (s.1 && p, s.2 && p && q)
def diagonal (s : Bool × Bool) : Prop := s.1 = s.2

theorem idempotent (p q : Bool) (s : Bool × Bool) :
    step p q (step p q s) = step p q s := by
  rcases s with ⟨b,c⟩
  cases p <;> cases q <;> cases b <;> cases c <;> rfl

theorem diagonal_preservation_iff (p q : Bool) :
    (∀ s, diagonal s → diagonal (step p q s)) ↔ (p = true → q = true) := by
  constructor
  · intro h hp
    have h' := h (true,true) rfl
    cases p <;> cases q <;> simp_all [diagonal,step]
  · intro h s eq
    rcases s with ⟨b,c⟩
    cases p <;> cases q <;> cases b <;> cases c <;> simp_all [diagonal,step]

theorem concrete_counterexample :
    diagonal (true,true) ∧ ¬ diagonal (step true false (true,true)) := by constructor <;> simp [diagonal,step]

end SAT.B12.IdempotenceNotPreservation
