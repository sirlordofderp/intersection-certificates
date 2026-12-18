import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
namespace SATOmega.C79.SingletonProduct

def output (i : Fin 16) : Fin 8 :=
  match i.val with
  | 0 => 7 | 1 => 6 | 2 => 2 | 3 => 0 | 4 => 1 | 5 => 7 | 6 => 7 | 7 => 7
  | 8 => 1 | 9 => 2 | 10 => 4 | 11 => 7 | 12 => 2 | 13 => 3 | 14 => 5 | _ => 1
def point (d : Fin 5) : Fin 16 :=
  match d.val with
  | 0 => 1 | 1 => 3 | 2 => 10 | 3 => 13 | _ => 14

theorem onto : Function.Surjective output := by
  change ∀ y : Fin 8, ∃ x : Fin 16, output x = y
  decide

theorem unique_preimage : ∀ d : Fin 5, ∀ i : Fin 16,
    output i = output (point d) ↔ i = point d := by decide

theorem distinct_labels : Function.Injective (fun d => output (point d)) := by
  change ∀ ⦃x y : Fin 5⦄, output (point x) = output (point y) → x = y
  decide

theorem pointwise_unique {I : Type} (d : I → Fin 5) (u : I → Fin 16) :
    (∀ i, output (u i) = output (point (d i))) ↔ u = point ∘ d := by
  constructor
  · exact fun h => funext fun i => (unique_preimage (d i) _).1 (h i)
  · rintro rfl i; rfl

def labels (n : Nat) (d : Fin n → Fin 5) := fun i => output (point (d i))
theorem range_equiv (n : Nat) : Nonempty ((Fin n → Fin 5) ≃ Set.range (labels n)) := by
  classical
  exact ⟨Equiv.ofInjective _ (fun x y h => funext fun i => distinct_labels (congrFun h i))⟩

theorem label_count (n : Nat) [Fintype (Set.range (labels n))] :
    Fintype.card (Set.range (labels n)) = 5 ^ n := by
  obtain ⟨e⟩ := range_equiv n
  rw [Fintype.card_congr e.symm]
  simp

-- Translated offsets of the four nonbase points from point 0.
def offsetSum (a b c d : Bool) : Nat :=
 (if a then (1 ^^^ 3) else 0) ^^^ (if b then (1 ^^^ 10) else 0) ^^^
 (if c then (1 ^^^ 13) else 0) ^^^ (if d then (1 ^^^ 14) else 0)
theorem independent_offsets (a b c d : Bool) :
    offsetSum a b c d = 0 ↔ (a=false ∧ b=false ∧ c=false ∧ d=false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
end SATOmega.C79.SingletonProduct
