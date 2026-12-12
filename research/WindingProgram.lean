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

end WindingProgram
