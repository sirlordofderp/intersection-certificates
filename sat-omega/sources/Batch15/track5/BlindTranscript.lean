import Mathlib.Data.Finset.Card

namespace SAT.B15.BlindTranscript

variable {E S Q A : Type} [DecidableEq E]

-- S contains the entire history that the observer uses; observations can
-- determine all subsequent queries. No restriction to a nonadaptive list.
def finish (ask : S → Q) (advance : S → A → S) (answer : Q → A) : Nat → S → S
  | 0, s => s
  | n+1, s => finish ask advance answer n (advance s (answer (ask s)))

def exposed (ask : S → Q) (advance : S → A → S) (base : Q → A)
    (touch : Q → Finset E) : Nat → S → Finset E
  | 0, _ => ∅
  | n+1, s => touch (ask s) ∪ exposed ask advance base touch n (advance s (base (ask s)))

theorem baseline_budget (ask : S → Q) (step : S → A → S) (base : Q → A)
    (touch : Q → Finset E) (cap : Nat) (bound : ∀ q, (touch q).card ≤ cap)
    (n : Nat) (s : S) : (exposed ask step base touch n s).card ≤ n*cap := by
  induction n generalizing s with
  | zero => simp [exposed]
  | succ n ih =>
    unfold exposed
    exact (Finset.card_union_le _ _).trans (by
      rw [Nat.succ_mul, Nat.add_comm (n*cap) cap]
      exact Nat.add_le_add (bound _) (ih _))

theorem untouched_trace (ask : S → Q) (step : S → A → S) (base alt : Q → A)
    (touch : Q → Finset E) (e : E) (agree : ∀ q, e ∉ touch q → alt q = base q)
    (n : Nat) (s : S) (h : e ∉ exposed ask step base touch n s) :
    finish ask step alt n s = finish ask step base n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [exposed, Finset.mem_union, not_or] at h
    simp only [finish, agree _ h.1]
    exact ih _ h.2

theorem budget_leaves_alias (ask : S → Q) (step : S → A → S)
    (base : Q → A) (alternate : E → Q → A) (edges : Finset E) (touch : Q → Finset E)
    (n p d : Nat) (bound : ∀ q, (touch q).card ≤ (p+1)*d)
    (agree : ∀ e ∈ edges, ∀ q, e ∉ touch q → alternate e q = base q)
    (s : S) (small : n*((p+1)*d) < edges.card) :
    ∃ e ∈ edges, finish ask step (alternate e) n s = finish ask step base n s := by
  classical
  have miss : ¬edges ⊆ exposed ask step base touch n s := by
    intro sub
    exact (Nat.not_le_of_lt small) ((Finset.card_le_card sub).trans
      (baseline_budget ask step base touch _ bound n s))
  obtain ⟨e, he, hm⟩ := Finset.not_subset.mp miss
  exact ⟨e, he, untouched_trace ask step base _ touch e (agree e he) n s hm⟩

end SAT.B15.BlindTranscript
