import Lean

namespace GSD.B07.GuardedChain

/-- The finite clause family has indices 0,...,m. Bits outside 1,...,m are ignored. -/
abbrev W := Bool × (Nat → Bool)
def bit (m : Nat) (y : Nat → Bool) (k : Nat) : Bool :=
  if k = 0 then true else if k ≤ m then y k else false
def Holds (m : Nat) (S : Nat → Prop) (w : W) : Prop :=
  w.1 = false ∨ ∀ j, j ≤ m → S j → bit m w.2 j = true → bit m w.2 (j+1) = true
def mix (a b c : W) : W :=
  (Bool.xor (Bool.xor a.1 b.1) c.1, fun i => Bool.xor (Bool.xor (a.2 i) (b.2 i)) (c.2 i))

theorem full_chain (m : Nat) (w : W) : Holds m (fun _ => True) w ↔ w.1 = false := by
  refine ⟨?_, Or.inl⟩
  rintro (h|h)
  · exact h
  · have reaches : ∀ k, k ≤ m+1 → bit m w.2 k = true := by
      intro k
      induction k with
      | zero => simp [bit]
      | succ k ih =>
        intro hk
        exact h k (by omega) trivial (ih (by omega))
    have := reaches (m+1) (by omega)
    simp [bit] at this
    omega

theorem proper_witness (m j : Nat) (S : Nat → Prop) (hj : j ≤ m) (cut : ¬ S j) :
    Holds m S (true, fun k => decide (k ≤ j)) := by
  right
  intro i _hi hs h
  have form : ∀ k, bit m (fun k => decide (k ≤ j)) k = decide (k ≤ j) := by
    intro k
    by_cases z : k = 0
    · simp [bit,z]
    · by_cases hkm : k ≤ m
      · simp [bit,z,hkm]
      · have hkj : ¬ k ≤ j := by omega
        simp [bit,z,hkm,hkj]
  rw [form] at h ⊢
  have h' : i ≤ j := of_decide_eq_true h
  have ne : i ≠ j := fun eq => cut (eq ▸ hs)
  exact decide_eq_true (by omega)

theorem proper_affine_hull (m j : Nat) (S : Nat → Prop) (hj : j ≤ m) (cut : ¬ S j)
    (P : W → Prop) (closed : ∀ a b c, P a → P b → P c → P (mix a b c))
    (sound : ∀ w, Holds m S w → P w) : ∀ w, P w := by
  rintro ⟨z,y⟩
  cases z with
  | false => exact sound _ (Or.inl rfl)
  | true =>
    let t := fun k => decide (k ≤ j)
    have h := closed (true,t) (false,t) (false,y)
      (sound _ (proper_witness m j S hj cut)) (sound _ (Or.inl rfl)) (sound _ (Or.inl rfl))
    have eq : mix (true,t) (false,t) (false,y) = (true,y) := by
      apply Prod.ext
      · rfl
      · funext i
        change Bool.xor (Bool.xor (t i) (t i)) (y i) = y i
        cases t i <;> cases y i <;> rfl
    exact eq ▸ h

end GSD.B07.GuardedChain
