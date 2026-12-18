import Lean

namespace SATOmega.C71.BranchWork

-- Proof-tree shape only, not a Lean implementation of a SAT procedure.
inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree

def balanced : Nat → Tree
  | 0 => .leaf
  | n+1 => .fork (balanced n) (balanced n)

def depth : Tree → Nat
  | .leaf => 0
  | .fork l r => Nat.max (depth l) (depth r) + 1

def leaves : Tree → Nat
  | .leaf => 1
  | .fork l r => leaves l + leaves r

theorem balanced_depth (n : Nat) : depth (balanced n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [balanced, depth, ih]

theorem balanced_leaves (n : Nat) : leaves (balanced n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [balanced, leaves, ih, Nat.pow_succ, Nat.mul_two]

def policy (haltedBy : Nat → Bool) (n : Nat) : Tree :=
  if haltedBy n then balanced n else .leaf

theorem policy_at_budget (haltedBy : Nat → Bool) (n : Nat) :
    (depth (policy haltedBy n), leaves (policy haltedBy n)) =
      (if haltedBy n then (n, 2^n) else (0, 1)) := by
  cases h : haltedBy n <;> simp [policy, h, balanced_depth, balanced_leaves, depth, leaves]

end SATOmega.C71.BranchWork

#print axioms SATOmega.C71.BranchWork.balanced_depth
#print axioms SATOmega.C71.BranchWork.balanced_leaves
#print axioms SATOmega.C71.BranchWork.policy_at_budget
