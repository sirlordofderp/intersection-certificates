import Lean

/- C069 G6. Prefix i selects one of two named exceptional ports. Suffix
   supplies independent Boolean membership flags for BOTH ordinary ports,
   so strings with zero/two ordinary ports are not silently excluded. -/
namespace Omega.C69.OwnerLanguages

def Local (used left right : Bool) : Prop :=
  (left ≠ right) ∧ (if used then right = false else left = false)

def Accept (p : I → Bool) (s : I → Bool × Bool) :=
  ∀ i, Local (p i) (s i).1 (s i).2

def complement (p : I → Bool) := fun i => (p i, !(p i))

theorem suffix_unique (p : I → Bool) (s : I → Bool × Bool) :
    Accept p s ↔ s = complement p := by
  constructor
  · intro ok; funext i
    change s i = (p i, !(p i))
    have hi := ok i
    generalize hs : s i = a at hi ⊢; rcases a with ⟨x,y⟩
    cases x <;> cases y <;> cases hp : p i <;> simp_all [Local]
  · rintro rfl; intro i
    change Local (p i) (p i) (!(p i))
    cases p i <;> simp [Local]

theorem languages_equal_iff (p q : I → Bool) :
    (∀ s, Accept p s ↔ Accept q s) ↔ p = q := by
  constructor
  · intro h
    have e := (suffix_unique q _).mp ((h (complement p)).mp ((suffix_unique p _).mpr rfl))
    exact funext fun i => congrArg Prod.fst (congrFun e i)
  · rintro rfl; intro s; rfl

theorem exact_keys_separate_all_patterns (key : (I → Bool) → K)
    (decode : K → (I → Bool × Bool) → Prop)
    (exactly : ∀ p s, decode (key p) s ↔ Accept p s) :
    ∀ p q, key p = key q → p = q := by
  intro p q e
  apply (languages_equal_iff p q).mp
  intro s; rw [← exactly, e, exactly]

/- Asymmetric one-pair example. Same exception price, same exception
   emission; only the ordinary port on the left remains in the catalogue. -/
theorem asymmetric_same_key_opposite_feasibility :
    (∃ l : Bool, Local true l false) ∧ ¬ (∃ l : Bool, Local false l false) := by
  constructor
  · exact ⟨true, by simp [Local]⟩
  · rintro ⟨l,h⟩; cases l <;> simp_all [Local]

end Omega.C69.OwnerLanguages
