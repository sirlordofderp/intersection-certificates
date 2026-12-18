import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace GSD.B06.ParityMoments

/-- Unnormalised sum of f(x + Hamming weight) over n-bit strings with
the specified weight parity. false = even. The recurrence partitions by last bit. -/
def paritySum : Nat → Bool → (Int → Int) → Int → Int
  | 0, b, f, x => if b then 0 else f x
  | n+1, b, f, x => paritySum n b f x + paritySum n (!b) f (x+1)

def diff : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | n+1, f, x => diff n f x - diff n f (x+1)

theorem parity_gap (n : Nat) (f : Int → Int) (x : Int) :
    paritySum n false f x - paritySum n true f x = diff n f x := by
  induction n generalizing x with
  | zero => simp [paritySum, diff]
  | succ n ih =>
    simp only [paritySum, Bool.not_false, Bool.not_true, diff]
    rw [← ih x, ← ih (x+1)]; ring

/-- Discrete product rule for multiplication by the input coordinate. -/
theorem diff_coordinate (n : Nat) (f : Int → Int) (x : Int) :
    diff (n+1) (fun y => y*f y) x =
      (x+(n: Int)+1) * diff (n+1) f x - ((n: Int)+1) * diff n f x := by
  induction n generalizing x with
  | zero => simp only [diff, Int.natCast_zero]; ring
  | succ n ih =>
    change diff (n+1) (fun y => y*f y) x - diff (n+1) (fun y => y*f y) (x+1) = _
    rw [ih x, ih (x+1)]
    simp only [diff, Nat.cast_succ]; ring

theorem low_differences (t n : Nat) (h : t < n) (x : Int) :
    diff n (fun y => y^t) x = 0 := by
  induction t generalizing n x with
  | zero =>
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) h)
    | succ n =>
      induction n generalizing x with
      | zero => simp [diff]
      | succ n ih =>
        change diff (n+1) (fun y => y^0) x - diff (n+1) (fun y => y^0) (x+1) = _
        rw [ih x (Nat.zero_lt_succ _), ih (x+1) (Nat.zero_lt_succ _)]; rfl
  | succ t ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      have h' : t < n := Nat.lt_of_succ_lt_succ h
      have hp : (fun y : Int => y^(t+1)) = (fun y => y*y^t) := by
        funext y; rw [pow_succ, mul_comm]
      rw [hp, diff_coordinate, ih (n+1) (Nat.lt_succ_of_lt h') x, ih n h' x]; ring

theorem diagonal_difference (m : Nat) (x : Int) :
    diff m (fun y => y^m) x = (-1 : Int)^m * (m.factorial : Int) := by
  induction m generalizing x with
  | zero => simp [diff]
  | succ m ih =>
    have hp : (fun y : Int => y^(m+1)) = (fun y => y*y^m) := by
      funext y; rw [pow_succ, mul_comm]
    rw [hp, diff_coordinate, low_differences m (m+1) (Nat.lt_succ_self _) x, ih,
        pow_succ, Nat.factorial_succ]
    simp only [Nat.cast_mul, Nat.cast_succ]; ring

/-- All unnormalised raw moments below m coincide across even/odd weight parity. -/
theorem lower_raw_moments_equal (m t : Nat) (h : t < m) :
    paritySum m false (fun y => y^t) 0 = paritySum m true (fun y => y^t) 0 := by
  apply sub_eq_zero.mp
  rw [parity_gap, low_differences t m h]

/-- First separating raw moment: exact signed difference before normalization. -/
theorem first_raw_moment_gap (m : Nat) :
    paritySum m false (fun y => y^m) 0 - paritySum m true (fun y => y^m) 0 =
    (-1 : Int)^m * (m.factorial : Int) := by rw [parity_gap, diagonal_difference]

/-- Both parity-conditioned populations have the same normalizing mass at n+1
bits, so equality of the unnormalised lower moments is not a scaling artifact. -/
theorem parity_population (n : Nat) (b : Bool) (x : Int) :
    paritySum (n+1) b (fun _ => 1) x = (2 : Int)^n := by
  induction n generalizing b x with
  | zero => cases b <;> rfl
  | succ n ih =>
    change paritySum (n+1) b _ x + paritySum (n+1) (!b) _ (x+1) = _
    rw [ih b x, ih (!b) (x+1), pow_succ]; ring

end GSD.B06.ParityMoments
