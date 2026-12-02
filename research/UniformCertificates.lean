import ChoiceRigidity

/-! Uniform certificates for all diagonal labelings of a fixed row-option
system. When a universally attainable probe exists, one can choose such a
probe and at most n+1 supports in advance, independent of the labels. -/
namespace UniformCertificates

open Finset AffineShortfall
open scoped BigOperators

variable {V : Type*} [Fintype V]

def Single (A : V → V → Bit) : Prop :=
  ∃ a : V → Bit, ∃ F : Finset (Finset V), F.card ≤ Fintype.card V + 1 ∧
    ∀ d : V → Bit, ∃ s ∈ F, Rigidity.Model A d s ∧ (∑ i ∈ s, a i) = 1

omit [Fintype V] in
private theorem forced {A : V → V → Bit} (loop : ∀ i, A i i = 0) {a d : V → Bit}
    {F : Finset (Finset V)} (hn : ∀ s ∈ F, Rigidity.Model A d s → (∑ i ∈ s, a i) ≠ 1)
    {i : V} (mem : {i} ∈ F) (one : a i = 1) : d i = 1 := by
  apply (bit_eq_zero_or_one _).resolve_left
  intro z
  have hm : Rigidity.Model A d {i} := by
    rintro w hw
    obtain rfl := mem_singleton.mp hw
    simp [loop,z]
  exact hn _ mem hm (by simpa using one)

theorem fork (A : V → V → Bit) (loop : ∀ i, A i i = 0) (hf : Rigidity.Fork A) :
    Single A := by
  classical
  obtain ⟨u,v,w,uv,vu,wu,uw⟩ := hf
  have neuv : u ≠ v := by rintro rfl; simp [loop] at uv
  have neuw : u ≠ w := by rintro rfl; simp [loop] at wu
  have nevw : v ≠ w := by rintro rfl; simp [uw] at uv
  let a (i : V) : Bit := if i = v ∨ i = w then 1 else 0
  let F : Finset (Finset V) := {{v},{w},{u,v},{u,w}}
  have small : F.card ≤ 4 := card_le_four
  have three := card_le_univ ({u,v,w} : Finset V)
  simp [neuv,neuw,nevw] at three
  refine ⟨a,F,by omega,?_⟩
  intro d
  by_contra! none
  have dv := forced loop none (i := v) (by simp [F]) (by simp [a])
  have dw := forced loop none (i := w) (by simp [F]) (by simp [a])
  rcases bit_eq_zero_or_one (d u) with du | du
  · apply none {u,w} (by simp [F]) (Rigidity.pair_model loop neuw (uw.trans du.symm) (wu.trans dw.symm))
    rw [sum_insert (by simpa using neuw), sum_singleton]
    simp [a,neuv,neuw]
  · apply none {u,v} (by simp [F]) (Rigidity.pair_model loop neuv (uv.trans du.symm) (vu.trans dv.symm))
    rw [sum_insert (by simpa using neuv), sum_singleton]
    simp [a,neuv,neuw]

theorem cycle (A : V → V → Bit) (loop : ∀ i, A i i = 0) (hc : Rigidity.BareCycle A) :
    Single A := by
  classical
  obtain ⟨s,⟨u,hu⟩,bare,pred,reg⟩ := Rigidity.regular_cycle A loop hc
  obtain ⟨v,hv,vu⟩ := pred u hu
  have ne : v ≠ u := by rintro rfl; simp [loop] at vu
  have uv := (bit_eq_zero_or_one (A u v)).resolve_right (fun e => bare u hu ⟨v,e,vu⟩)
  let k : Bit := ∑ _w ∈ s.erase u, (1 : Bit)
  let a (i : V) : Bit := if i = u then 1+k else 1
  have odds : (∑ i ∈ s, a i) = 1 := by
    rw [← add_sum_erase s a hu]
    have eq : (∑ w ∈ s.erase u, a w) = k :=
      sum_congr rfl fun w hw => by simp [a,ne_of_mem_erase hw]
    simp [eq,a,add_assoc,CharTwo.add_self_eq_zero]
  let singles := (s.erase u).image (fun i => ({i} : Finset V))
  let extra : Finset V := if a u = 1 then {u} else {v,u}
  let F := insert s (insert extra singles)
  have c₁ := card_insert_le s (insert extra singles)
  have c₂ := card_insert_le extra singles
  have c₃ : singles.card ≤ (s.erase u).card := card_image_le
  have c₄ := card_erase_lt_of_mem hu
  have c₅ := card_le_univ s
  refine ⟨a,F,by dsimp only [F]; omega,?_⟩
  intro d
  by_contra! none
  have others (i : V) (his : i ∈ s) (hi : i ≠ u) : d i = 1 := by
    apply forced loop none (i := i) _ (by simp [a,hi])
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_erase.mpr ⟨hi,his⟩)))
  by_cases du : d u = 1
  · apply none s (mem_insert_self _ _) _ odds
    intro i hi
    by_cases e : i = u
    · subst i; exact (reg u hi).trans du.symm
    · exact (reg i hi).trans (others i hi e).symm
  · have hExtra : extra ∈ F := mem_insert_of_mem (mem_insert_self _ _)
    have au : a u ≠ 1 := by
      intro e
      exact du (forced loop none (i := u) (by simpa [extra,e] using hExtra) e)
    have uz := (bit_eq_zero_or_one _).resolve_right du
    have az := (bit_eq_zero_or_one _).resolve_right au
    have hm := Rigidity.pair_model loop ne (vu.trans (others v hv ne).symm) (uv.trans uz.symm)
    apply none {v,u} (by simpa [extra,au] using hExtra) hm
    rw [sum_insert (by simpa using ne), sum_singleton, az]
    simp [a,ne]

/-- For a finite vertex set and arbitrary option types, uniform
attainability for some probe is equivalent to having one probe and a
single predetermined list of at most n+1 supports covering all labelings. -/
theorem choice_uniform_iff {J : V → Type*} (A : ChoiceRigidity.Rows V J)
    (loop : ∀ i o, A i o i = 0) :
    ChoiceRigidity.AlwaysOdd A ↔
      ∃ a : V → Bit, ∃ F : Finset (Finset V), F.card ≤ Fintype.card V + 1 ∧
        ∀ d : (i : V) → J i → Bit, ∃ s ∈ F, ChoiceRigidity.Model A d s ∧ (∑ i ∈ s, a i) = 1 := by
  classical
  constructor
  · intro h
    have pick : ∃ p, Single (ChoiceRigidity.select A p) := by
      rcases (ChoiceRigidity.always_odd_iff A loop).mp h with split | cycle'
      · obtain ⟨p,hp⟩ := ChoiceRigidity.split_selection A loop split
        exact ⟨p, fork _ (ChoiceRigidity.select_loop A p loop) hp⟩
      · obtain ⟨p,hp⟩ := ChoiceRigidity.cycle_selection A cycle'
        exact ⟨p, cycle _ (ChoiceRigidity.select_loop A p loop) hp⟩
    obtain ⟨p,a,F,size,works⟩ := pick
    refine ⟨a,F,size,fun d => ?_⟩
    obtain ⟨s,mem,hm,odd⟩ := works (ChoiceRigidity.selectLabel p d)
    exact ⟨s,mem,ChoiceRigidity.model_of_selection A p d s hm,odd⟩
  · rintro ⟨a,F,_,h⟩
    refine ⟨a,fun d => ?_⟩
    obtain ⟨s,_,hm,odd⟩ := h d
    exact ⟨s,hm,odd⟩

end UniformCertificates
