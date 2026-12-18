import Mathlib.Data.Fintype.Prod

namespace SAT.B08.QuadraticGuard
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
-- The constant, three linear and three distinct quadratic ANF coefficients in order.
abbrev Q := Bool × Bool × Bool × Bool × Bool × Bool × Bool
def ev (q : Q) (u v w : Bool) : Bool :=
  Bool.xor q.1 (Bool.xor (u && q.2.1) (Bool.xor (v && q.2.2.1)
    (Bool.xor (w && q.2.2.2.1) (Bool.xor (u && v && q.2.2.2.2.1)
    (Bool.xor (u && w && q.2.2.2.2.2.1) (v && w && q.2.2.2.2.2.2))))))
def agrees (q : Q) : Prop := ∀ u v : Bool, ev q u v false = (u && v)
instance (q : Q) : Decidable (agrees q) := by unfold agrees; infer_instance
-- XOR over the upper face is the cubic coefficient of w times this polynomial.
def upperParity (q : Q) := Bool.xor (ev q false false true) (Bool.xor (ev q false true true)
                                (Bool.xor (ev q true false true) (ev q true true true)))
def model (x u v w : Bool) : Prop := x = (u && v) ∧ (w && x) = false ∧ w = false

theorem feasible_exactly_on_zero_face (u v w : Bool) :
    (∃ x, model x u v w) ↔ w = false := by
  unfold model; cases u <;> cases v <;> cases w <;> decide

theorem forced_coefficient : ∀ q, agrees q → q.2.2.2.2.1 = true := by decide

theorem unavoidable_upper_parity : ∀ q, agrees q → upperParity q = true := by decide

theorem quadratic_faces_have_equal_parity : ∀ q : Q,
    Bool.xor (ev q false false false) (Bool.xor (ev q false true false)
      (Bool.xor (ev q true false false) (ev q true true false))) = upperParity q := by decide

theorem times_w_not_quadratic (q : Q) (h : agrees q) :
    ¬ ∃ d : Q, ∀ u v w, ev d u v w = (w && ev q u v w) := by
  rintro ⟨d, hd⟩
  have lo := quadratic_faces_have_equal_parity d
  unfold upperParity at lo
  simp [hd] at lo
  have hi := unavoidable_upper_parity q h
  unfold upperParity at hi
  rw [lo] at hi
  simp at hi

end SAT.B08.QuadraticGuard
