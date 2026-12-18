/-
 SAT-Omega40 C08/G6 first paragraph, equality relation with all first halves read
 before the second halves. Only the midpoint memory claim, NOT run-time bounds.
-/
import Lean

namespace SATArchive.C08

def Faithful {W S : Type} (remember : W → S) (accept : S → W → Prop) :=
  ∀ a b, accept (remember a) b ↔ a = b

theorem midpoint_injective {W S : Type} {remember : W → S} {accept : S → W → Prop}
    (h : Faithful remember accept) : ∀ a b, remember a = remember b → a = b := by
  intro a b hab
  apply (h a b).mp
  rw [hab]
  exact (h b b).mpr rfl

-- A finite n-bit prefix has 2^n choices (represented by its natural binary index).
-- Every exact representation therefore exhibits 2^n pairwise distinct midpoint states.
theorem midpoint_lower (n : Nat) {S : Type} (remember : Fin (2^n) → S)
    (accept : S → Fin (2^n) → Prop) (h : Faithful remember accept) :
    ∃ f : Fin (2^n) → S, ∀ a b, a ≠ b → f a ≠ f b :=
  ⟨remember, fun _ _ hne heq => hne (midpoint_injective h _ _ heq)⟩

theorem midpoint_sharp (W : Type) : Faithful (fun a : W => a) (fun s b => s = b) :=
  fun _ _ => Iff.rfl

end SATArchive.C08

-- Inspect dependencies of each exported statement.
#print axioms SATArchive.C08.midpoint_injective
#print axioms SATArchive.C08.midpoint_lower
#print axioms SATArchive.C08.midpoint_sharp
