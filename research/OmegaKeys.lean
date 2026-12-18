import Std

/- SAT-Ω C80/G6, Trevor Ponto and Dots. At the A-first-pass cut one
occurrence of each variable is consumed by A. B consumes both occurrences
of each variable together, positive first. No general SAT lower bound. -/
namespace OmegaKeys

/-- An unmatched occurrence exists when B has read neither occurrence
or has read both. At the half-read variable both saw the positive one. -/
def pending (b i : Nat) := b ≤ 2*i ∨ 2*i+2 ≤ b

def mixed {n : Nat} (w : Fin n → Bool) := ∃ i j, w i ≠ w j

def slot {k : Nat} (h : Fin (k+1)) (i : Fin k) : Fin (k+1) :=
  ⟨if i.val < h.val then i.val else i.val + 1, by split <;> omega⟩

def fill {k : Nat} (hk : 0 < k) (h : Fin (k+1)) (x : Fin k → Bool)
    (j : Fin (k+1)) : Bool :=
  if lt : j.val < h.val then x ⟨j.val, by omega⟩
  else if gt : h.val < j.val then x ⟨j.val-1, by omega⟩
  else !(x ⟨0,hk⟩)

theorem read_slot {k : Nat} (hk : 0 < k) (h : Fin (k+1))
    (x : Fin k → Bool) (i : Fin k) :
    fill hk h x (slot h i) = x i := by
  by_cases hi : i.val < h.val
  · simp [slot,fill,hi]
  · have gt : h.val < i.val+1 := by omega
    have nlt : ¬ i.val+1 < h.val := by omega
    simp [slot,fill,hi,gt,nlt]

/-- For every B prefix there are at least 2^k coherent patterns on
k+1 variables. Each has an explicit completion satisfying both clauses. -/
theorem patterns (k b : Nat) (hk : 0 < k) :
    ∃ words : (Fin k → Bool) → Fin (k+1) → Bool,
      (∀ x, mixed (words x)) ∧
      ∀ x y, (∀ j, pending b j.val → words x j = words y j) → x = y := by
  let h : Fin (k+1) := ⟨min k (b/2), by omega⟩
  refine ⟨fill hk h,?_,?_⟩
  · intro x
    refine ⟨h,slot h ⟨0,hk⟩,?_⟩
    rw [read_slot]
    simp [fill]
  · intro x y eq
    funext i
    have pend : pending b (slot h i).val := by
      simp [pending,slot,h]
      split <;> omega
    simpa only [read_slot] using eq (slot h i) pend

/-- Equal keys permit only a suffix-independent additive difference.
Nonnegative costs and a zero completion on both sides then force the
same zero completions. Use one suffix from each side. -/
theorem key_injective {P K S : Type} (key : P → K) (score : P → S → Nat)
    (finish : P → S)
    (zero : ∀ p, score p (finish p) = 0)
    (different : ∀ p q, key p = key q → score p (finish q) = 0 → p = q)
    (constant : ∀ p q, key p = key q → ∀ u v,
      score p u + score q v = score q u + score p v) :
    Function.Injective key := by
  intro p q eq
  have h := constant p q eq (finish p) (finish q)
  rw [zero,zero] at h
  exact different p q eq (by omega)

end OmegaKeys
