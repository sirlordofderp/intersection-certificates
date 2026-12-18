import Lean

/- C64/G6: m copies of r=q followed by a final r≤q.
   Count red tokens as natural numbers; all other tokens are blue. -/
namespace Omega.C64.SharedCatalogue

def red : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + red bs

private theorem red_append (a b : List Bool) : red (a ++ b) = red a + red b := by
  induction a with
  | nil => simp [red]
  | cons v vs ih => simp [red, ih, Nat.add_assoc]

private theorem red_copies (m : Nat) (q : Bool) :
    red (List.replicate m q) = if q then m else 0 := by
  induction m with
  | zero => cases q <;> rfl
  | succ m ih => cases q <;> simp_all [List.replicate,red,Nat.add_comm]

def Attained (m r : Nat) : Prop :=
  ∃ q b : Bool, (b = true → q = true) ∧ red (List.replicate m q ++ [b]) = r

theorem shared_count_exact (m r : Nat) : Attained m r ↔ r = 0 ∨ r = m ∨ r = m+1 := by
  constructor
  · rintro ⟨q,b,h,e⟩
    rw [red_append, red_copies] at e
    cases q <;> cases b <;> simp_all [red]
  · rintro (rfl|rfl|rfl)
    · exact ⟨false,false,by simp,by simp [red_append,red_copies,red]⟩
    · exact ⟨true,false,by simp,by simp [red_append,red_copies,red]⟩
    · exact ⟨true,true,by simp,by simp [red_append,red_copies,red]⟩

def Independent (n r : Nat) := ∃ xs : List Bool, xs.length = n ∧ red xs = r

private theorem red_le_length (xs : List Bool) : red xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons b xs ih => cases b <;> simp [red] <;> omega

theorem independent_count_exact (n r : Nat) : Independent n r ↔ r ≤ n := by
  constructor
  · rintro ⟨xs,hlen,hr⟩; rw [← hlen,← hr]; exact red_le_length xs
  · intro h
    refine ⟨List.replicate r true ++ List.replicate (n-r) false, ?_, ?_⟩
    · simp; omega
    · simp [red_append,red_copies]

theorem ghost_one (m : Nat) (hm : 2 ≤ m) :
    Independent (m+1) 1 ∧ ¬ Attained m 1 := by
  rw [independent_count_exact,shared_count_exact]; omega

/- An actual equal-weight multiset of m coherent outcomes: m-1 all-blue
   worlds and one world with m reds. Average one, but not one has count one. -/
theorem coherent_mean_one (m : Nat) (hm : 2 ≤ m) :
    Attained m 0 ∧ Attained m m ∧ ((m-1)*0 + 1*m = ((m-1)+1)*1) ∧ ¬ Attained m 1 := by
  simp [shared_count_exact]; omega

end Omega.C64.SharedCatalogue
