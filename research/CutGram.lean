import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CutGram

variable {K : Type*} [Field K]

def line (a z w : K) (pos : Bool) : Prop :=
  if pos then w = a*z + a^2 else w = a*z

/-- Two distinct positive lines determine their intersection. -/
theorem pair {a b z w : K} (ab : a ≠ b)
    (p : w = a*z + a^2) (q : w = b*z + b^2) :
    z = -(a+b) ∧ w = -(a*b) := by
  have key : (a-b)*(z+(a+b)) = 0 := by linear_combination q - p
  have nz : a-b ≠ 0 := sub_ne_zero.mpr ab
  have u := (mul_eq_zero.mp key).resolve_left nz
  constructor
  · exact eq_neg_of_add_eq_zero_left u
  · linear_combination p + a * u

/-- The third positive line would repeat a slope. A negative line
would force the reciprocal of c to equal the sum of two reciprocals. -/
theorem twoPositive {a b c z w : K} {s : Bool}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (avoid : a*b ≠ c*(a+b))
    (p : line a z w true) (q : line b z w true) (r : line c z w s) : False := by
  have h := pair ab p q
  cases s with
  | true =>
    have k := pair ac p r
    apply bc
    exact add_left_cancel (neg_injective (h.1.symm.trans k.1))
  | false =>
    change w = c*z at r
    apply avoid
    rw [h.1,h.2,mul_neg] at r
    exact neg_injective r

/-- A negative sign also forces a nonzero first coordinate of a
separating vector whose final coordinate is one. -/
theorem twoNegative {a b z w : K} (ab : a ≠ b) (nz : z ≠ 0)
    (p : line a z w false) (q : line b z w false) : False := by
  change w = a*z at p
  change w = b*z at q
  exact ab (mul_right_cancel₀ nz (p.symm.trans q))

theorem triple {a b c z w : K} {i j k : Bool}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : a*b ≠ c*(a+b)) (v : a*c ≠ b*(a+c)) (t : b*c ≠ a*(b+c))
    (p : line a z w i) (q : line b z w j) (r : line c z w k)
    (nz : i = false ∨ j = false ∨ k = false → z ≠ 0) : False := by
  cases i <;> cases j <;> cases k
  · exact twoNegative ab (nz (by simp)) p q
  · exact twoNegative ab (nz (by simp)) p q
  · exact twoNegative ac (nz (by simp)) p r
  · exact twoPositive bc ab.symm ac.symm t q r p
  · exact twoNegative bc (nz (by simp)) q r
  · exact twoPositive ac ab bc.symm v p r q
  · exact twoPositive ab ac bc u p q r
  · exact twoPositive ab ac bc u p q r

/-- Force the reciprocal condition by a common binary linear test. -/
theorem reciprocal (f : K →+ ZMod 2) (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (pa : f a⁻¹ = 1) (pb : f b⁻¹ = 1) (pc : f c⁻¹ = 1) :
    a*b ≠ c*(a+b) := by
  intro e
  have id : c⁻¹ = a⁻¹ + b⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero ha hb)
    rw [congrArg (fun x => c⁻¹ * x) e, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
        add_mul, ← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm a b,
        ← mul_assoc, inv_mul_cancel₀ hb, one_mul, add_comm]
  rw [id, map_add, pa, pb] at pc
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) pc

theorem orthogonal (f : K →+ ZMod 2) (a x y : K) (t : Bool) :
    f (x*(a*y + (if t then a^2 else 0)) + y*(a*x)) +
      f (a^2*x) * (if t then 1 else 0) = 0 := by
  have cancels (u : ZMod 2) : u + u = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have e : x*(a*y + (if t then a^2 else 0)) + y*(a*x) =
      (x*a*y+x*a*y) + (if t then a^2*x else 0) := by
    cases t <;> simp <;> ring
  rw [e, map_add, map_add, cancels, zero_add]
  cases t <;> simp [cancels]

end CutGram
