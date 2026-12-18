/-
  SAT-Omega40 C02/G6 report, first paragraph.
  Translate each two-clause exclusive-or gate to inequality (first theorem).
  Finite index I := Fin m specializes the following general statements to the source.
-/
import Lean

namespace SATArchive.C02

abbrev PairBit := Bool × Bool
def TwoClauses (p : PairBit) : Prop :=
  (p.1 = true ∨ p.2 = true) ∧ (p.1 = false ∨ p.2 = false)
def Legal {ι : Type} (x : ι → PairBit) : Prop := ∀ i, (x i).1 ≠ (x i).2

theorem clauses_iff_opposite (p : PairBit) : TwoClauses p ↔ p.1 ≠ p.2 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [TwoClauses]

theorem all_clauses_iff_legal {ι : Type} (x : ι → PairBit) :
    (∀ i, TwoClauses (x i)) ↔ Legal x :=
  ⟨fun h i => (clauses_iff_opposite _).mp (h i),
   fun h i => (clauses_iff_opposite _).mpr (h i)⟩

def swapOne (p : PairBit) (m : Bool) : PairBit := if m then (p.2,p.1) else p
def swap {ι : Type} (x : ι → PairBit) (m : ι → Bool) (i : ι) := swapOne (x i) (m i)

theorem swap_legal {ι : Type} (x : ι → PairBit) (m : ι → Bool) (hx : Legal x) :
    Legal (swap x m) := by
  intro i
  cases hi : m i <;> simp only [swap, hi, swapOne, Bool.false_eq_true, ↓reduceIte]
  · exact hx i
  · exact Ne.symm (hx i)

private theorem swap_to (p q : PairBit) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    swapOne p (decide (p.1 ≠ q.1)) = q := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [swapOne]

theorem transitive {ι : Type} (x y : ι → PairBit) (hx : Legal x) (hy : Legal y) :
    ∃ m, swap x m = y :=
  ⟨fun i => decide ((x i).1 ≠ (y i).1), funext fun i => swap_to _ _ (hx i) (hy i)⟩

-- Cap is a subset of assignments. Forward closure under every independent pair swap
-- suffices; the selected nonempty subset of models cannot be proper.
theorem nonempty_closed_selects_all {ι : Type} (Cap : (ι → PairBit) → Prop)
    (sound : ∀ x, Cap x → Legal x) (nonempty : ∃ x, Cap x)
    (closed : ∀ x m, Cap x → Cap (swap x m)) :
    ∀ x, Cap x ↔ Legal x := by
  rcases nonempty with ⟨a, ha⟩
  intro b
  constructor
  · exact sound b
  · intro hb
    rcases transitive a b (sound a ha) hb with ⟨m,hm⟩
    rw [← hm]
    exact closed a m ha

theorem no_closed_single_model {ι : Type} (i : ι) (x : ι → PairBit) (hx : Legal x) :
    ¬ ∀ m, swap x m = x := by
  intro hall
  have h := congrFun (hall (fun _ => true)) i
  have heq := congrArg Prod.snd h
  exact hx i heq

-- An invariant raw partial assignment represented with Option Bool on each port:
-- its pins are equal within every pair. If any model extends it, every port is unpinned.
def Matches (v : Option Bool) (b : Bool) : Prop := ∀ t, v = some t → t = b

theorem invariant_compatible_pin_empty {ι : Type}
    (p : ι → Option Bool × Option Bool)
    (inv : ∀ i, (p i).1 = (p i).2)
    (w : ι → PairBit) (hw : Legal w)
    (fits : ∀ i, Matches (p i).1 (w i).1 ∧ Matches (p i).2 (w i).2) :
    ∀ i, (p i).1 = none ∧ (p i).2 = none := by
  intro i
  cases h : (p i).1 with
  | none => exact ⟨rfl, (inv i).symm.trans h⟩
  | some t =>
    have e₁ := (fits i).1 t h
    have e₂ := (fits i).2 t ((inv i).symm.trans h)
    exact False.elim (hw i (e₁.symm.trans e₂))

-- The pin invariant above is equivalent to literal invariance under all pair swaps.
def swapPins {ι : Type} (p : ι → Option Bool × Option Bool) (m : ι → Bool) (i : ι) :=
  if m i then ((p i).2, (p i).1) else p i

theorem raw_pin_invariance_iff {ι : Type} (p : ι → Option Bool × Option Bool) :
    (∀ m, swapPins p m = p) ↔ ∀ i, (p i).1 = (p i).2 := by
  constructor
  · intro h i
    exact congrArg Prod.snd (congrFun (h (fun _ => true)) i)
  · intro h m
    funext i
    cases hm : m i with
    | false => simp [swapPins, hm]
    | true =>
      simp only [swapPins, hm, ↓reduceIte]
      exact Prod.ext (h i).symm (h i)

end SATArchive.C02

-- Inspect dependencies of each exported statement.
#print axioms SATArchive.C02.clauses_iff_opposite
#print axioms SATArchive.C02.all_clauses_iff_legal
#print axioms SATArchive.C02.swap_legal
#print axioms SATArchive.C02.transitive
#print axioms SATArchive.C02.nonempty_closed_selects_all
#print axioms SATArchive.C02.no_closed_single_model
#print axioms SATArchive.C02.invariant_compatible_pin_empty
#print axioms SATArchive.C02.raw_pin_invariance_iff
