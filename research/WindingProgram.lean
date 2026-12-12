import WindingLift
import Mathlib.Data.Fintype.BigOperators

namespace WindingProgram
open WindingLift

/-- Two six-cycles of identical prescribed residue. Their difference at
the next precision is fixed to zero exactly on the active branch. -/
theorem gate (s t : ℤ) (hs : s = 0 ∨ s = 2) :
    (∃ a b : ℤ, a % 4 = s ∧ b % 4 = s ∧ Short 6 a ∧ Short 6 b ∧
      (4*t+a-b) % 8 = 0) ↔ (s = 0 → t % 2 = 0) := by
  constructor
  · rintro ⟨a,b,ha,hb,⟨x,hx,hxl,hxu,_⟩,⟨y,hy,hyl,hyu,_⟩,r⟩ h
    omega
  · intro h
    by_cases e : t % 2 = 0
    · exact ⟨s, s, by omega, by omega, ⟨s, by omega⟩, ⟨s, by omega⟩, by omega⟩
    · exact ⟨2, -2, by omega, by omega, ⟨2, by omega⟩, ⟨-2, by omega⟩, by omega⟩

/-- Factor the private cycles out of a whole system, retaining all
shared choices. This is the algebra after the square relations. -/
theorem switchSystem {I Y : Type*} (s : I → ℤ) (terms : Y → I → ℤ)
    (hs : ∀ i, s i = 0 ∨ s i = 2) :
    (∃ (y : Y) (a b : I → ℤ), ∀ i, a i % 4 = s i ∧ b i % 4 = s i ∧ Short 6 (a i) ∧ Short 6 (b i) ∧
      (4*terms y i + a i - b i) % 8 = 0) ↔
    (∃ y, ∀ i, s i = 0 → terms y i % 2 = 0) := by
  constructor
  · rintro ⟨y,a,b,h⟩
    exact ⟨y, fun i => (gate _ _ (hs i)).mp ⟨a i,b i,h i⟩⟩
  · rintro ⟨y,h⟩
    have e := fun i => (gate _ _ (hs i)).mpr (h i)
    choose a b hab using e
    exact ⟨y, a, b, hab⟩

/-- A boundary made of squares transports its winding across one layer.
Values r are edge labels on the radial links. -/
theorem strip (n : ℕ) (u v r : ℕ → ℤ)
    (h : ∀ i < n, (u i + r (i+1) - v i - r i) % 8 = 0) :
    ((∑ i ∈ Finset.range n, u i) + r n - (∑ i ∈ Finset.range n, v i) - r 0) % 8 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- The lift chooses t active coordinates. A disabled discrepancy
contributes one further unit. The reserve suffices to pay every carry. -/
theorem carry (t k b e : ℤ) (ht : 0 ≤ t) (hk : t ≤ k)
    (hb : b = 0 ∨ b = 1) (he : e = 0 ∨ e = 1) (ok : (t+b+e) % 2 = 0) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ (k+b+1)/2 ∧ 4*(t+b+e) + 2*(-4)*c = 0 := by
  exact ⟨(t+b+e)/2, by omega⟩

def foldHeight (z : ℤ) := if z > 0 then z - 1 else z + 1

theorem foldEdges (u v : ℤ) (edge : u-v = 1 ∨ u-v = -1) :
    (foldHeight u - u = 1 ∨ foldHeight u - u = -1) ∧
    (foldHeight u - foldHeight v = 1 ∨ foldHeight u - foldHeight v = -1) := by
  unfold foldHeight
  split_ifs <;> omega

def after (z : ℤ) : ℕ → ℤ
  | 0 => z
  | n+1 => foldHeight (after z n)

theorem foldBound (z : ℤ) (n : ℕ) :
    -max 1 (|z| - (n : ℤ)) ≤ after z n ∧ after z n ≤ max 1 (|z| - (n : ℤ)) := by
  induction n with
  | zero =>
    simp only [after, Nat.cast_zero, sub_zero]
    have h := neg_abs_le z
    have k := le_abs_self z
    omega
  | succ n ih =>
    rw [after]
    unfold foldHeight
    split <;> omega

theorem cap (z : ℤ) (n : ℕ) (h : |z| ≤ (n : ℤ)) :
    after z (n+1) = 0 ∨ after z (n+1) = 1 := by
  have := foldBound z n
  rw [after]
  unfold foldHeight
  split <;> omega

end WindingProgram
