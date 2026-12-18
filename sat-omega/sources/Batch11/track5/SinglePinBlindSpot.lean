import Lean

namespace SAT.B11.SinglePinBlindSpot

-- Edges 0,...,m-1; cut at vertex k. An observed edge must lie in a short arc.
def visible (m d k e : Nat) : Prop := (e < k ∧ k ≤ d) ∨ (k ≤ e ∧ m-k ≤ d)

theorem middle_edge_invisible {m d : Nat} (many : 2*d < m) :
    d < m ∧ ∀ k, k ≤ m → ¬ visible m d k d := by
  constructor
  · omega
  · intro k hk hv
    rcases hv with h | h <;> omega

-- A deterministic adaptive observer chooses its next cut from the response history.
def history {R : Type} (choose : List R → Nat) (reply : Nat → R) : Nat → List R
  | 0 => []
  | n+1 => let h := history choose reply n; reply (choose h) :: h

theorem no_adaptive_distinction {R : Type} {m d : Nat} (many : 2*d < m)
    (choose : List R → Nat) (bounded : ∀ h, choose h ≤ m)
    (base flip : Nat → R)
    (locality : ∀ k, k ≤ m → ¬ visible m d k d → base k = flip k) :
    ∀ n, history choose base n = history choose flip n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [history, ih]
    rw [locality _ (bounded _) ((middle_edge_invisible many).2 _ (bounded _))]

end SAT.B11.SinglePinBlindSpot
