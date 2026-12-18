import Mathlib.Tactic

namespace SATOmega.C74.CountProjections

-- h j x says that item j emits element x. A selection is its support.
def OneAt {J X : Type} (h : J → X → Prop) (s : J → Prop) (x : X) : Prop :=
  ∃! j, s j ∧ h j x

theorem singleton_attainable {J X : Type} (h : J → X → Prop)
    (cover : ∀ x, ∃ j, h j x) (x : X) : ∃ s, OneAt h s x := by
  obtain ⟨j,hj⟩ := cover x
  exact ⟨fun k => k=j, j, ⟨rfl,hj⟩, fun k hk => hk.1⟩

theorem pair_attainable {J X : Type} (h : J → X → Prop)
    (cover : ∀ x, ∃ j, h j x) (x y : X) :
    ∃ s, OneAt h s x ∧ OneAt h s y := by
  classical
  by_cases common : ∃ j, h j x ∧ h j y
  · obtain ⟨j,hx,hy⟩ := common
    exact ⟨fun k => k=j, ⟨j,⟨rfl,hx⟩,fun k hk => hk.1⟩,
        ⟨j,⟨rfl,hy⟩,fun k hk => hk.1⟩⟩
  · obtain ⟨a,ha⟩ := cover x
    obtain ⟨b,hb⟩ := cover y
    refine ⟨fun j => j=a ∨ j=b, ?_, ?_⟩
    · refine ⟨a,⟨Or.inl rfl,ha⟩,?_⟩
      rintro j ⟨hja|rfl,hx⟩
      · exact hja
      · exact (common ⟨_,hx,hb⟩).elim
    · refine ⟨b,⟨Or.inr rfl,hb⟩,?_⟩
      rintro j ⟨rfl|hjb,hy⟩
      · exact (common ⟨_,ha,hy⟩).elim
      · exact hjb

def penalty {X : Type} [Fintype X] (c : X → Int) : Int :=
  Finset.univ.sum (fun i => (c i-1)^2)

theorem penalty_zero_iff {X : Type} [Fintype X] (c : X → Int) :
    penalty c = 0 ↔ ∀ i, c i = 1 := by
  classical
  constructor
  · intro h i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s:=Finset.univ) (f:=fun i => (c i-1)^2) (fun j _ => sq_nonneg _)).mp h
    have hi := hz i (Finset.mem_univ i)
    nlinarith
  · intro h
    simp [penalty,h]

theorem inequality_iff_no_exact {Path X : Type} [Fintype X]
    (c : Path → X → Int) :
    (∀ p, 1 ≤ penalty (c p)) ↔ ¬ ∃ p, ∀ i, c p i = 1 := by
  constructor
  · rintro h ⟨p,hp⟩
    have hz := (penalty_zero_iff (c p)).2 hp
    have hpos := h p
    omega
  · intro h p
    have hn : penalty (c p) ≠ 0 := fun hz => h ⟨p,(penalty_zero_iff (c p)).1 hz⟩
    have nonneg : 0 ≤ penalty (c p) := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    omega

end SATOmega.C74.CountProjections
