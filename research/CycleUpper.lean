import CycleList

/-! A fixed list of exactly n+1 supports on a directed cycle, matching the
lower bound for any uniform odd probe. -/
namespace CycleUpper

open AffineShortfall (Bit bit_eq_zero_or_one)
open Finset
open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- On every directed cycle of order at least three, an odd probe admits a
single family of exactly n+1 supports covering every diagonal labeling. -/
theorem exists_optimal_family (hn : 3 ≤ n) :
    ∃ (a : ZMod n → Bit) (B : Finset (Finset (ZMod n))), B.card = n + 1 ∧
      ∀ d : ZMod n → Bit, ∃ s ∈ B, Rigidity.Model CycleList.cycle d s ∧
        (∑ i ∈ s, a i) = 1 := by
  classical
  have cast_ne (m : ℕ) (hm : 0 < m) (lt : m < n) : (m : ZMod n) ≠ 0 := by
    intro e
    exact (Nat.not_le_of_gt lt) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m n).mp e))
  have one : (1 : ZMod n) ≠ 0 := by simpa using cast_ne 1 (by omega) (by omega)
  have two : (1 : ZMod n) + 1 ≠ 0 := by
    simpa [one_add_one_eq_two] using cast_ne 2 (by omega) (by omega)
  let u : ZMod n := 1
  let k : Bit := ∑ _i ∈ (univ : Finset (ZMod n)).erase u, (1 : Bit)
  let a (i : ZMod n) : Bit := if i = u then 1 + k else 1
  have odd : (∑ i ∈ (univ : Finset (ZMod n)), a i) = 1 := by
    rw [← add_sum_erase univ a (mem_univ u)]
    have h : (∑ i ∈ (univ : Finset (ZMod n)).erase u, a i) = k :=
      sum_congr rfl fun i hi => by simp [a,ne_of_mem_erase hi]
    simp [h,a,add_assoc,CharTwo.add_self_eq_zero]
  let pick : Option (ZMod n) → Finset (ZMod n)
    | none => univ
    | some i => if i = u ∧ a u = 0 then {0,u} else {i}
  let B := univ.image pick
  have member (t : Option (ZMod n)) : pick t ∈ B := mem_image_of_mem _ (mem_univ _)
  have cover (d : ZMod n → Bit) :
      ∃ s ∈ B, Rigidity.Model CycleList.cycle d s ∧ (∑ i ∈ s, a i) = 1 := by
    by_cases single : ∃ i, a i = 1 ∧ d i = 0
    · obtain ⟨i, ai, di⟩ := single
      have h : ¬(i = u ∧ a u = 0) := by rintro ⟨rfl,z⟩; exact zero_ne_one (z.symm.trans ai)
      refine ⟨{i}, by simpa [pick,h] using member (some i), ?_, by simp [ai]⟩
      intro j hj
      obtain rfl := mem_singleton.mp hj
      simp [CycleList.cycle,one,di]
    have labeled (i : ZMod n) (ai : a i = 1) : d i = 1 :=
      (bit_eq_zero_or_one _).resolve_left (fun e => single ⟨i, ai, e⟩)
    by_cases du : d u = 1
    · refine ⟨univ, member none, ?_, odd⟩
      intro i _
      have di : d i = 1 := by
        by_cases e : i = u
        · simpa [e] using du
        · exact labeled i (by simp [a,e])
      simp [CycleList.cycle,di]
    have dz := (bit_eq_zero_or_one _).resolve_right du
    have az := (bit_eq_zero_or_one (a u)).resolve_right (fun h => du (labeled u h))
    have zu : (0 : ZMod n) ≠ u := Ne.symm one
    have a0 : a 0 = 1 := by simp [a,zu]
    have d0 := labeled 0 a0
    refine ⟨{0,u}, by simpa [pick,az] using member (some u), ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [CycleList.cycle,u,one,d0]
      · obtain rfl := mem_singleton.mp hi
        have d1 : d (1 : ZMod n) = 0 := dz
        simp [CycleList.cycle,u,one,two,d1]
    · rw [sum_insert (by simpa using zu), sum_singleton, a0, az, add_zero]
  refine ⟨a,B,?_,cover⟩
  apply Nat.le_antisymm _ (CycleList.card_ge_of_uniform B a cover)
  simpa using (card_image_le (s := (univ : Finset (Option (ZMod n)))) (f := pick))

end CycleUpper
