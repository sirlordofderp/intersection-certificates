/- Fixed four-coordinate instance of the C16/G6 degree obstruction.
   Boolean multiplication is conjunction. For the column equation A x = e₄
   over F₂, the unitriangular row equations reduce to the four equalities
   below. This is not a general inverse or a SAT algorithm. -/
namespace SAT.B14.CubicInverseCorner

def column (a b c x₁ x₂ x₃ x₄ : Bool) : Prop :=
  x₄ = true ∧ x₃ = (c && x₄) ∧ x₂ = (b && x₃) ∧ x₁ = (a && x₂)

def quad (k l m n p q r a b c : Bool) : Bool :=
  Bool.xor k (Bool.xor (l && a) (Bool.xor (m && b) (Bool.xor (n && c)
    (Bool.xor (p && a && b) (Bool.xor (q && a && c) (r && b && c))))))

theorem forced_corner (a b c x₁ x₂ x₃ x₄ : Bool)
    (h : column a b c x₁ x₂ x₃ x₄) : x₁ = (a && (b && c)) := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  cases c <;> rfl

-- All seven squarefree monomials of degree at most two are included.
theorem quadratic_cannot_match :
    ∀ k l m n p q r : Bool, ¬ ∀ a b c : Bool,
      quad k l m n p q r a b c = (a && (b && c)) := by decide

theorem no_quadratic_inverse_corner (k l m n p q r : Bool) :
    ¬ ∀ a b c : Bool, ∃ x₂ x₃ x₄, column a b c (quad k l m n p q r a b c) x₂ x₃ x₄ := by
  intro hyp
  apply quadratic_cannot_match k l m n p q r
  intro a b c
  obtain ⟨x₂,x₃,x₄,h⟩ := hyp a b c
  exact forced_corner a b c _ _ _ _ h

end SAT.B14.CubicInverseCorner
