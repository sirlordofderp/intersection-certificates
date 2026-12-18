import Mathlib.Data.Finset.Card

namespace SATOmega.C45.Countdown
inductive State (X : Type) | start (x : X) | run (c : Nat) | done deriving DecidableEq
def step {X : Type} (n : Nat) (pred : X → Bool) : State X → State X
| .start x => if pred x then .run (2^n-1) else .done
| .run 0 => .done
| .run (c+1) => .run c
| .done => .done
def left {X : Type} (n : Nat) (pred : X → Bool) : State X → Nat
| .start x => if pred x then 2^n+1 else 1
| .run c => c+1
| .done => 0
def rank {X : Type} (n : Nat) : State X → Nat
| .start _ => 2^n+1
| .run c => c+1
| .done => 0
def after {X : Type} (n : Nat) (p : X → Bool) : Nat → State X → State X
| 0,s => s
| k+1,s => after n p k (step n p s)

theorem decreases {X : Type} (n : Nat) (p : X → Bool) (s : State X) (hs : s ≠ .done) :
    rank n (step n p s) < rank n s := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide) 
  cases s with
  | done => contradiction
  | run j => cases j <;> simp [step,rank]
  | start x => cases h : p x <;> simp [step,rank,h]; omega

theorem one_step_clock {X : Type} (n : Nat) (p : X → Bool) (s : State X) :
    left n p (step n p s) = left n p s - 1 := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  cases s with
  | done => rfl
  | run j => cases j <;> simp [step,left]
  | start x => cases h : p x <;> simp [step,left,h]; omega

theorem left_after {X : Type} (n : Nat) (p : X → Bool) (k : Nat) (s : State X) :
    left n p (after n p k s) = left n p s - k := by
  induction k generalizing s with
  | zero => simp [after]
  | succ k ih => rw [after, ih, one_step_clock]; omega

theorem clock_zero {X : Type} (n : Nat) (p : X → Bool) (s : State X) :
    left n p s = 0 ↔ s = .done := by
  cases s with
  | done => simp [left]
  | run j => simp [left]
  | start x => cases h : p x <;> simp [left,h]

theorem exact_hitting_time {X : Type} (n k : Nat) (p : X → Bool) (x : X) :
    after n p k (.start x) = .done ↔ (if p x then 2^n+1 else 1) ≤ k := by
  rw [← clock_zero n p, left_after, left, Nat.sub_eq_zero_iff_le]

theorem uniform_one_step {X : Type} (n : Nat) (p : X → Bool) :
    (∀ x, after n p 1 (.start x) = .done) ↔ ∀ x, p x = false := by
  have pos : 0 < 2^n := Nat.pow_pos (by decide)
  constructor
  · intro h x
    have hh := (exact_hitting_time n 1 p x).1 (h x)
    cases hx : p x with
    | false => rfl
    | true =>
      rw [hx] at hh
      change 2^n + 1 ≤ 1 at hh
      omega
  · intro h x
    simp [after,step,h]

end SATOmega.C45.Countdown
