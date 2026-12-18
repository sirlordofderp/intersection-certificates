import Lean

namespace GSD.SAT.C061

-- The state may represent a whole assignment. Keep i tests its i-th coordinate.
def applyFresh {I S : Type} (step : I → S → S) : List I → S → S
  | [], x => x
  | i :: is, x => applyFresh step is (step i x)

theorem fresh_preserves {I S : Type} (ok : S → Prop) (keep : I → S → Prop)
    (step : I → S → S)
    (valid : ∀ i x, ok x → ok (step i x))
    (enters : ∀ i x, ok x → keep i (step i x))
    (frame : ∀ i j x, j ≠ i → ok x → keep j x → keep j (step i x))
    (is : List I) (x : S) (hx : ok x) :
    ok (applyFresh step is x) ∧
    ∀ j, (j ∈ is ∨ keep j x) → keep j (applyFresh step is x) := by
  induction is generalizing x with
  | nil => exact ⟨hx, fun _ h => h.elim (by simp) id⟩
  | cons i rest ih =>
    have cont := ih (step i x) (valid i x hx)
    refine ⟨cont.1, fun j h => cont.2 j ?_⟩
    by_cases he : j = i
    · subst j; exact Or.inr (enters i x hx)
    · cases h with
      | inl mem =>
        rcases List.mem_cons.mp mem with m | m
        · exact False.elim (he m)
        · exact Or.inl m
      | inr old => exact Or.inr (frame i j x he hx old)

inductive Val | zero | one | two deriving DecidableEq
open Val
abbrev allowed (p : Val × Val) := ¬ (p.1 = one ∧ p.2 = one)
def choose : Val → Val → Val
  | zero, zero => one
  | zero, _ => two
  | v, _ => v
def left (p : Val × Val) := (choose p.1 p.2, p.2)
def right (p : Val × Val) := (p.1, choose p.2 p.1)
def stale (p : Val × Val) := ((left p).1, (right p).2)

theorem individually_valid (x y : Val) : allowed (x,y) →
    allowed (left (x,y)) ∧ allowed (right (x,y)) ∧
    (left (x,y)).1 ≠ zero ∧ (right (x,y)).2 ≠ zero := by
  cases x <;> cases y <;> decide

theorem stale_fails : allowed (zero,zero) ∧ ¬ allowed (stale (zero,zero)) ∧
    right (left (zero,zero)) = (one,two) ∧ left (right (zero,zero)) = (two,one) := by
  decide

end GSD.SAT.C061

#print axioms GSD.SAT.C061.fresh_preserves
#print axioms GSD.SAT.C061.individually_valid
#print axioms GSD.SAT.C061.stale_fails
