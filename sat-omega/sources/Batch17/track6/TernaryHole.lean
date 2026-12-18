namespace SAT.B17.TernaryHole

/-- The seven triples other than the all-false triple. -/
def allowed (a b c : Bool) : Prop := a = true ∨ b = true ∨ c = true

/-- Every pair assignment occurs in each of the three marginal relations. -/
theorem full_binary_projections (a b : Bool) :
    (∃ c, allowed a b c) ∧ (∃ c, allowed a c b) ∧ (∃ c, allowed c a b) :=
  ⟨⟨true, Or.inr (Or.inr rfl)⟩, ⟨true, Or.inr (Or.inl rfl)⟩, ⟨true, Or.inl rfl⟩⟩

/-- Joining the pair projections admits a spurious all-false tuple. -/
theorem missing_triple_survives :
    ((∃ c, allowed false false c) ∧ (∃ b, allowed false b false) ∧
      (∃ a, allowed a false false)) ∧ ¬allowed false false false := by
  exact ⟨full_binary_projections false false, by simp [allowed]⟩

/-- No conjunction of three pair predicates on the original coordinates
    defines this relation. No claim about additional hidden variables. -/
theorem no_pairwise_presentation :
    ¬ ∃ P Q R : Bool → Bool → Prop, ∀ a b c,
      allowed a b c ↔ P a b ∧ Q a c ∧ R b c := by
  rintro ⟨P, Q, R, h⟩
  have hp := ((h false false true).1 (Or.inr (Or.inr rfl))).1
  have hq := ((h false true false).1 (Or.inr (Or.inl rfl))).2.1
  have hr := ((h true false false).1 (Or.inl rfl)).2.2
  exact missing_triple_survives.2 ((h false false false).2 ⟨hp,hq,hr⟩)

end SAT.B17.TernaryHole
