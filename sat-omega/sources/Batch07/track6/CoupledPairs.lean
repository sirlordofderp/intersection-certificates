import Lean
namespace SATOmega.C67.CoupledPairs

def allowed (group b c : Bool) : Prop := if group then b ≠ c else b = c
def cover (b0 c0 b1 c1 : Bool) : Prop :=
  allowed false b0 c0 ∧ allowed true b1 c1 ∧ b0 ≠ b1 ∧ c0 ≠ c1

theorem full_projections (g x : Bool) :
    (∃ y, allowed g x y) ∧ (∃ z, allowed g z x) := by
  cases g
  · exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩
  · cases x
    · exact ⟨⟨true, by simp [allowed]⟩,⟨true, by simp [allowed]⟩⟩
    · exact ⟨⟨false, by simp [allowed]⟩,⟨false, by simp [allowed]⟩⟩

theorem separate_matchings :
    (∃ b0 b1 : Bool, b0 ≠ b1 ∧ (∃ c, allowed false b0 c) ∧ (∃ c, allowed true b1 c)) ∧
    (∃ c0 c1 : Bool, c0 ≠ c1 ∧ (∃ b, allowed false b c0) ∧ (∃ b, allowed true b c1)) := by
  exact ⟨⟨false,true,by decide,(full_projections false false).1,(full_projections true true).1⟩,
         ⟨false,true,by decide,(full_projections false false).2,(full_projections true true).2⟩⟩

theorem no_joint_matching (b0 c0 b1 c1 : Bool) : ¬cover b0 c0 b1 c1 := by
  cases b0 <;> cases c0 <;> cases b1 <;> cases c1 <;> simp [cover,allowed]
end SATOmega.C67.CoupledPairs
