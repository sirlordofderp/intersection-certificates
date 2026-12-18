import Mathlib.Data.Fintype.Prod

namespace GSD.B07.NonjointPencil
abbrev V := Bool × Bool × Bool
def add (x y : V) : V := (Bool.xor x.1 y.1, Bool.xor x.2.1 y.2.1, Bool.xor x.2.2 y.2.2)
def scale (a : Bool) (v : V) : V := if a then v else (false,false,false)
def d₁ (v : V) : V := (v.2.2,v.1,false)
def d₂ (v : V) : V := (v.2.1,false,v.1)
def d (i j : Bool) (v : V) : V := add (scale i (d₁ v)) (scale j (d₂ v))
def pencil (i j : Bool) (v : V) : V := add v (d i j v)
def prod (v : V) : V := d₁ (d₂ v)
def iterate (f : V → V) : Nat → V → V
| 0,v => v
| n+1,v => f (iterate f n v)

theorem pointwise_cube_zero : ∀ i j v, d i j (d i j (d i j v)) = (false,false,false) := by decide

theorem pencil_bijective : ∀ i j : Bool,
    (∀ v w, pencil i j v = pencil i j w → v=w) ∧
    (∀ w, ∃ v, pencil i j v = w) := by decide

theorem product_formula (v : V) : prod v = (v.1,v.2.1,false) := rfl

theorem no_joint_nilpotence (n : Nat) :
    iterate prod n (true,false,false) = (true,false,false) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih]; rfl

end GSD.B07.NonjointPencil
