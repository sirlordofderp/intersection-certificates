import Rigidity
import Mathlib.Data.ZMod.Basic

/-! A directed cycle forces a linear-size witness family uniformly over
the labelings. The lower bound holds even when the probe may be chosen. -/
namespace CycleList

open AffineShortfall (Bit)
open Finset
open scoped BigOperators

variable {n : ℕ} [NeZero n]

def cycle (i j : ZMod n) : Bit := if j = i + 1 then 1 else 0

def labeling (k : Option (ZMod n)) (i : ZMod n) : Bit :=
  if k = some i then 0 else 1

omit [NeZero n] in
private theorem adjacent_sum (s : Finset (ZMod n)) (i : ZMod n) :
    (∑ j ∈ s, cycle i j) = if i + 1 ∈ s then 1 else 0 := by
  simp [cycle]

private theorem hit (k : ZMod n) (s : Finset (ZMod n)) (hs : s.Nonempty)
    (h : Rigidity.Model cycle (labeling (some k)) s) : k ∈ s := by
  classical
  by_contra hk
  have closed (i) (hi : i ∈ s) : i+1 ∈ s := by
    have e := h i hi
    rw [adjacent_sum] at e
    by_contra hn
    have ne : k ≠ i := fun eq => hk (eq ▸ hi)
    simp [hn, labeling, ne] at e
  obtain ⟨u,hu⟩ := hs
  have orbit (t : ℕ) : u + (t : ZMod n) ∈ s := by
    induction t with
    | zero => simpa using hu
    | succ t ih => simpa [Nat.cast_succ, ← add_assoc] using closed _ ih
  have atK := orbit (k-u).val
  exact hk (by simpa [ZMod.natCast_zmod_val] using atK)

/-- One nonempty support can serve at most one labeling among all ones and
the n choices with a unique zero. -/
theorem distinct_contexts (s : Finset (ZMod n)) (hs : s.Nonempty)
    {k l : Option (ZMod n)} (hk : Rigidity.Model cycle (labeling k) s)
    (hl : Rigidity.Model cycle (labeling l) s) : k = l := by
  have compare (i : ZMod n) (hi : i ∈ s) : labeling k i = labeling l i :=
    (hk i hi).symm.trans (hl i hi)
  cases k with
  | none =>
    cases l with
    | none => rfl
    | some l => simpa [labeling] using compare l (hit l s hs hl)
  | some k =>
    have e := compare k (hit k s hs hk)
    by_contra ne
    have nl : l ≠ some k := Ne.symm ne
    simp [labeling, nl] at e

/-- Any fixed family realizing one prescribed odd probe on every diagonal
of a directed cycle contains at least n+1 supports. -/
theorem card_ge_of_uniform (B : Finset (Finset (ZMod n))) (a : ZMod n → Bit)
    (covers : ∀ d : ZMod n → Bit, ∃ s ∈ B, Rigidity.Model cycle d s ∧ (∑ i ∈ s, a i) = 1) :
    n + 1 ≤ B.card := by
  classical
  choose pick mem model odd using fun k => covers (labeling k)
  let f (k : Option (ZMod n)) : B := ⟨pick k, mem k⟩
  have inj : Function.Injective f := by
    intro k l eq
    have e : pick k = pick l := congrArg Subtype.val eq
    have nonempty : (pick k).Nonempty := by
      by_contra! empty
      have h := odd k
      simp [Finset.not_nonempty_iff_eq_empty.mp (by simpa using empty)] at h
    exact distinct_contexts (pick k) nonempty (model k) (e ▸ model l)
  simpa using Fintype.card_le_of_injective f inj

end CycleList
