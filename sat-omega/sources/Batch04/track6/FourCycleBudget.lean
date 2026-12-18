import Lean

namespace SATOmega.C68.FourCycle

-- Equal parity at a degree-two vertex means both incident bits agree.
structure Edges where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

abbrev legal (e : Edges) : Prop :=
  e.a = e.b ∧ e.b = e.c ∧ e.c = e.d ∧ e.d = e.a

def selectAll (b : Bool) : Edges := ⟨b,b,b,b⟩

theorem legal_iff_all_same (e : Edges) :
    legal e ↔ e = selectAll false ∨ e = selectAll true := by
  cases e with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

def cost (w : Nat) (e : Edges) : Nat := if e.a then w else 0

theorem exact_iff_endpoint_cost (w q : Nat) :
    (∃ e, legal e ∧ cost w e = q) ↔ q = 0 ∨ q = w := by
  constructor
  · rintro ⟨e, hl, hc⟩
    rcases (legal_iff_all_same e).mp hl with rfl | rfl
    · exact Or.inl hc.symm
    · exact Or.inr hc.symm
  · rintro (rfl | rfl)
    · exact ⟨selectAll false, by decide, rfl⟩
    · exact ⟨selectAll true, by decide, rfl⟩

theorem budget_one_not_exact :
    (∃ e, legal e ∧ cost 2 e ≤ 1) ∧ ¬ (∃ e, legal e ∧ cost 2 e = 1) := by
  refine ⟨⟨selectAll false, by decide, by decide⟩, ?_⟩
  intro h
  have := (exact_iff_endpoint_cost 2 1).mp h
  omega

end SATOmega.C68.FourCycle

#print axioms SATOmega.C68.FourCycle.legal_iff_all_same
#print axioms SATOmega.C68.FourCycle.exact_iff_endpoint_cost
#print axioms SATOmega.C68.FourCycle.budget_one_not_exact
