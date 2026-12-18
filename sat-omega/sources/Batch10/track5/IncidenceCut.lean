import Mathlib.Data.Finset.Card

namespace SAT.B10.IncidenceCut
variable {E V : Type} [DecidableEq E]

def touches (p : E → V × V) (side : V → Bool) (bit : Bool) (e : E) : Bool :=
  (side (p e).1 == bit) || (side (p e).2 == bit)

def crosses (p : E → V × V) (side : V → Bool) (e : E) : Bool :=
  xor (side (p e).1) (side (p e).2)

theorem two_sides (p : E → V × V) (s : V → Bool) (e : E) :
    (touches p s true e && touches p s false e) = crosses p s e := by
  unfold touches crosses
  cases s (p e).1 <;> cases s (p e).2 <;> rfl

def supported (x : E → Bool) (admitted : E → Bool) : Prop :=
  ∀ e, x e = true → admitted e = true

theorem intersection_of_coordinate_spaces (p : E → V × V) (s : V → Bool) (x : E → Bool) :
    (supported x (touches p s true) ∧ supported x (touches p s false)) ↔
      supported x (crosses p s) := by
  constructor
  · rintro ⟨a,b⟩ e h
    rw [← two_sides, a e h, b e h]
    rfl
  · intro hx
    have sides : ∀ e, x e = true → touches p s true e = true ∧ touches p s false e = true := by
      intro e he
      have ht := hx e he
      rw [← two_sides] at ht
      cases h₁ : touches p s true e <;> cases h₂ : touches p s false e <;> simp_all
    exact ⟨fun e h => (sides e h).1, fun e h => (sides e h).2⟩

theorem shared_coordinate_count (p : E → V × V) (s : V → Bool) (es : Finset E) :
    (es.filter (fun e => (touches p s true e && touches p s false e) = true)).card =
      (es.filter (fun e => crosses p s e = true)).card := by
  simp only [two_sides]
end SAT.B10.IncidenceCut
