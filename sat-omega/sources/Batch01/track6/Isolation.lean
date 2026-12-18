import Lean

/- SAT-Ω80 C75 G5: the isolating-deletion step, independent of the
circuit/rectangle counting steps. Graphs are retained-edge predicates.
Matching terms are actual bijections, not supersets or arbitrary monomials. -/
namespace C75.Isolation

universe u v
variable {R : Type u} {C : Type v}
def Perfect (m : R → C) : Prop :=
  (∀ x y, m x = m y → x = y) ∧ (∀ j, ∃ i, m i = j)
def Survives (g : R → C → Prop) (m : R → C) : Prop := ∀ i, g i (m i)
def Only (m : R → C) : R → C → Prop := fun i j => j = m i

theorem isolated_iff (m w : R → C) :
    Survives (Only m) w ↔ w = m := by
  constructor
  · exact fun h => funext h
  · intro eq; cases eq; exact fun _ => rfl

/-- Existence of a represented *actual* witness for an isolating deletion
is exactly whether its particular matching is represented. -/
theorem isolated_covered_iff (represented : (R → C) → Prop) (m : R → C) :
    (∃ w, Perfect w ∧ represented w ∧ Survives (Only m) w) ↔
    Perfect m ∧ represented m := by
  constructor
  · rintro ⟨w, hp, hr, hs⟩
    have e := (isolated_iff m w).1 hs
    cases e
    exact ⟨hp,hr⟩
  · rintro ⟨hp,hr⟩
    exact ⟨m,hp,hr,(isolated_iff m m).2 rfl⟩

/-- Positive one-witness success in every future context forces the
representation to cover all matchings and conversely. -/
theorem universal_coverage_iff (represented : (R → C) → Prop) :
    (∀ g : R → C → Prop, (∃ m, Perfect m ∧ Survives g m) →
       ∃ w, Perfect w ∧ represented w ∧ Survives g w) ↔
    ∀ m, Perfect m → represented m := by
  constructor
  · intro all m hm
    exact ((isolated_covered_iff represented m).1
      (all (Only m) ⟨m,hm,(isolated_iff m m).2 rfl⟩)).2
  · intro covers g hx
    obtain ⟨m,hm,hs⟩ := hx
    exact ⟨m,hm,covers m hm,hs⟩

#print axioms isolated_iff
#print axioms isolated_covered_iff
#print axioms universal_coverage_iff
end C75.Isolation
