namespace SAT.B10.OverlappingChoices
/-- The first two coordinates and the common value of the nonempty tail. -/
abbrev Mask := Bool × Bool × Bool
abbrev allowed (m : Mask) : Prop := xor m.1 m.2.1 = m.2.2 ∧ m ≠ (false,false,false)
abbrev disjoint (m n : Mask) : Prop :=
  (m.1 && n.1) = false ∧ (m.2.1 && n.2.1) = false ∧ (m.2.2 && n.2.2) = false
def a : Mask := (true,true,false)
def b : Mask := (true,false,true)
def c : Mask := (false,true,true)
def weight (t : Nat) (m : Mask) : Nat :=
  (if m.1 then 1 else 0) + (if m.2.1 then 1 else 0) + (if m.2.2 then t else 0)
theorem choices (m : Mask) : allowed m ↔ m = a ∨ m = b ∨ m = c := by
  obtain ⟨i,j,k⟩ := m
  cases i <;> cases j <;> cases k <;> decide

theorem terminal {m n : Mask} (hm : allowed m) (hn : allowed n) :
    ¬ disjoint m n := by
  rcases (choices _).mp hm with h|h|h <;> subst m <;>
    rcases (choices _).mp hn with h|h|h <;> subst n <;> decide

theorem unequal_terminal_sizes (n : Nat) :
    weight (n+2) a = 2 ∧ weight (n+2) b = n+3 ∧ weight (n+2) c = n+3 ∧
    weight (n+2) a < weight (n+2) b := by
  simp [weight,a,b,c,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> omega
end SAT.B10.OverlappingChoices
