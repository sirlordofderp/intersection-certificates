import Mathlib.LinearAlgebra.Dimension.Constructions

namespace CycleElimination

variable {I : Type*}
abbrev Mask (I : Type*) := I → Prop

def Edges (s : Equiv.Perm I) (p q a b : Mask I) : Prop :=
  ∀ i, (a i → (b i ↔ p i)) ∧ (b i → (a (s i) ↔ q i))

def OnCycle (s : Equiv.Perm I) : Prop :=
  ∀ f : Mask I, (∀ i, f i → f (s i)) → (∃ i, f i) → ∀ i, f i

def Clear (p q : Mask I) : Prop := ∀ i, p i ∧ q i

def zero : Mask I := fun _ => False
def one : Mask I := fun _ => True

/-- Under a break, some legal word has a one on both sides.
The sparse cases use a pair at a transition or two nonadjacent vertices. -/
theorem mixed (s : Equiv.Perm I) (cycle : OnCycle s)
    (step : ∀ i, s i ≠ i) (two : ∀ i, s (s i) ≠ i)
    (p q : Mask I) (bad : ¬ Clear p q) :
    ∃ a b, Edges s p q a b ∧ a ≠ zero ∧ b ≠ zero := by
  classical
  by_cases t : ∃ i, p i ∧ ¬ q i
  · obtain ⟨i,hi,ni⟩ := t
    refine ⟨(· = i),(· = i),?_,fun h => ?_,fun h => ?_⟩
    · intro j
      constructor <;> rintro rfl <;> simp [hi,ni,step]
    · exact (show ¬ zero i from id) (by rw [← h])
    · exact (show ¬ zero i from id) (by rw [← h])
  by_cases u : ∃ i, q i ∧ ¬ p (s i)
  · obtain ⟨i,hi,ni⟩ := u
    refine ⟨(· = s i),(· = i),?_,fun h => ?_,fun h => ?_⟩
    · intro j
      constructor <;> intro e <;> subst j <;> simp [hi,ni,step]
    · exact (show ¬ zero (s i) from id) (by rw [← h])
    · exact (show ¬ zero i from id) (by rw [← h])
  push Not at t u
  have np (i : I) : ¬ p i := by
    intro h
    have all := cycle p (fun j a => u j (t j a)) ⟨i,h⟩
    exact bad (fun j => ⟨all j,t j (all j)⟩)
  have nq (i : I) : ¬ q i := fun h => np (s i) (u i h)
  obtain ⟨i,_⟩ : ∃ i, ¬ (p i ∧ q i) := Classical.not_forall.mp bad
  refine ⟨(· = i),(· = s i),?_,fun h => ?_,fun h => ?_⟩
  · intro j
    constructor <;> intro e <;> subst j <;> simp [np,nq,two,Ne.symm (step i)]
  · exact (show ¬ zero i from id) (by rw [← h])
  · exact (show ¬ zero (s i) from id) (by rw [← h])

/-- Against any forbidden second side one can realize a nonzero first
side. If all first edges transmit, use one or two consecutive pairs. -/
theorem side (s : Equiv.Perm I) (cycle : OnCycle s)
    (step : ∀ i, s i ≠ i) (two : ∀ i, s (s i) ≠ i)
    (p q g : Mask I) (bad : ¬ Clear p q) :
    ∃ a b, Edges s p q a b ∧ a ≠ zero ∧ b ≠ g := by
  classical
  by_cases z : g = zero
  · rw [z]; exact mixed s cycle step two p q bad
  by_cases h : ∃ i, ¬ p i
  · obtain ⟨i,hi⟩ := h
    refine ⟨(· = i),zero,?_,fun e => ?_,Ne.symm z⟩
    · intro j
      simp [zero]
      rintro rfl
      exact hi
    · exact (show ¬ zero i from id) (by rw [← e])
  push Not at h
  obtain ⟨i,ni⟩ := Classical.not_forall.mp bad
  have nq : ¬ q i := fun e => ni ⟨h i,e⟩
  let single : Mask I := (· = i)
  by_cases eq : single = g
  · let j := s.symm i
    have ji : s j = i := s.apply_symm_apply i
    have ne : j ≠ i := by intro e; exact step j (ji.trans e.symm)
    by_cases br : q j
    · let pair : Mask I := fun k => k = i ∨ k = j
      refine ⟨pair,pair,?_,?_,?_⟩
      · intro k
        constructor
        · exact fun hk => iff_of_true hk (h k)
        · rintro (rfl|rfl)
          · have n : s k ≠ j := by intro e; exact two k (by rw [e,ji])
            simp [pair,step,n,nq]
          · simp [pair,ji,br]
      · intro e
        exact (show ¬ zero i from id) (by rw [← e]; exact Or.inl rfl)
      · intro e
        exact ne (show single j by rw [eq,← e]; exact Or.inr rfl)
    · refine ⟨(· = j),(· = j),?_,?_,?_⟩
      · intro k
        constructor <;> intro e <;> subst k <;> simp [br,step,h]
      · intro e
        exact (show ¬ zero j from id) (by rw [← e])
      · intro e
        exact ne (show single j by rw [eq,← e])
  · refine ⟨single,single,?_,?_,eq⟩
    · intro k
      dsimp [single]
      constructor <;> intro e <;> subst k <;> simp [nq,step,h]
    · intro e
      exact (show ¬ zero i from id) (by rw [← e])

/-- Exact private feasibility after normalizing the edge observations.
The side clauses forbid f and g respectively. -/
theorem criterion (s : Equiv.Perm I) (cycle : OnCycle s)
    (step : ∀ i, s i ≠ i) (two : ∀ i, s (s i) ≠ i)
    (p q f g : Mask I) :
    (∃ a b, Edges s p q a b ∧ a ≠ f ∧ b ≠ g) ↔
      (¬ Clear p q ∨ (zero ≠ f ∧ zero ≠ g) ∨ (one ≠ f ∧ one ≠ g)) := by
  classical
  constructor
  · rintro ⟨a,b,ed,fa,gb⟩
    by_cases c : Clear p q
    · right
      have ab : ∀ i, a i → b i := fun i ai => ((ed i).1 ai).mpr (c i).1
      have ba : ∀ i, b i → a (s i) := fun i bi => ((ed i).2 bi).mpr (c i).2
      by_cases u : ∃ i, a i
      · have aa := cycle a (fun j aj => ba j (ab j aj)) u
        have ae : a = one := funext fun i => propext (iff_true_intro (aa i))
        have be : b = one := funext fun i => propext (iff_true_intro (ab i (aa i)))
        exact Or.inr ⟨ae ▸ fa,be ▸ gb⟩
      · have na : ∀ i, ¬ a i := fun i ai => u ⟨i,ai⟩
        have ae : a = zero := funext fun i => propext (iff_false_intro (na i))
        have be : b = zero := funext fun i =>
          propext (iff_false_intro fun bi => na (s i) (ba i bi))
        exact Or.inl ⟨ae ▸ fa,be ▸ gb⟩
    · exact Or.inl c
  · have base : Edges s p q zero zero := by intro i; simp [zero]
    intro rhs
    by_cases bad : ¬ Clear p q
    · by_cases nf : zero = f
      · rw [← nf]
        exact side s cycle step two p q g bad
      by_cases ng : zero = g
      · have rot : ¬ Clear q (fun i => p (s i)) := by
          intro h
          exact bad fun i => ⟨by simpa using (h (s.symm i)).2,(h i).1⟩
        obtain ⟨b,a,ed,b0,ax⟩ :=
          side s cycle step two q (fun i => p (s i)) (fun i => f (s i)) rot
        refine ⟨fun i => a (s.symm i),b,?_,?_,ng ▸ b0⟩
        · intro i
          constructor
          · intro ai
            simpa using (ed (s.symm i)).2 ai
          · intro bi
            simpa using (ed i).1 bi
        · intro h
          apply ax
          funext i
          simpa using congrFun h (s i)
      · exact ⟨zero,zero,base,nf,ng⟩
    · have c := not_not.mp bad
      rcases rhs with h | ⟨af,bg⟩ | ⟨af,bg⟩
      · exact (h c).elim
      · exact ⟨zero,zero,base,af,bg⟩
      · exact ⟨one,one,fun i => by simp [one,(c i).1,(c i).2],af,bg⟩

end CycleElimination
