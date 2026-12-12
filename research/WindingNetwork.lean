import WindingLift

namespace WindingNetwork

variable {V : Type*}

/-- Paths in the subgraph induced by active vertices. -/
inductive Connects (E : V → V → Prop) (active : V → Prop) (s : V) : V → Prop where
  | start : active s → Connects E active s s
  | step {a b : V} : Connects E active s a → E a b → active b → Connects E active s b

/-- Closed walk between two active spokes. The multiple of four cannot
be plus or minus two, the other two permitted windings at length ten. -/
theorem same (a b : ℤ) (ha : a % 4 = 0) (hb : b % 4 = 0)
    (h : WindingLift.Short 10 (a-b)) : a % 8 = b % 8 := by
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := h
  omega

theorem seam (a b c d e : ℤ) (h₁ : (b-a) % 4 = 1) (h₂ : (c-b) % 4 = 1)
    (h₃ : (d-c) % 4 = 1) (h₄ : (e-d) % 4 = 1)
    (p : WindingLift.Short 7 (b-a)) (q : WindingLift.Short 7 (c-b))
    (r : WindingLift.Short 7 (d-c)) (s : WindingLift.Short 7 (e-d)) :
    a % 8 ≠ e % 8 := by
  have gap (u v : ℤ) (h : (v-u) % 4 = 1) (k : WindingLift.Short 7 (v-u)) :
      (v-u) % 8 = 1 := by
    obtain ⟨x,hx,hl,hu,_⟩ := k
    omega
  have := gap a b h₁ p
  have k := gap b c h₂ q
  have l := gap c d h₃ r
  have m := gap d e h₄ s
  omega

/-- Necessity from modular tests and constructive sufficiency at the
terminal layer. The returned labels have a two-unit Lipschitz bound. -/
theorem transfer {E : V → V → Prop} {active : V → Prop} {s t : V}
    (sym : ∀ a b, E a b → E b a) (hs : active s) (ht : active t) :
    ((∃ f : V → ℤ, f s % 8 ≠ f t % 8 ∧ (∀ v, active v → f v % 4 = 0) ∧
        ∀ a b, E a b → active a → active b → WindingLift.Short 10 (f a - f b)) →
      ¬Connects E active s t) ∧
    (¬Connects E active s t →
      ∃ g : V → ℤ, g s = 0 ∧ g t = 4 ∧
        (∀ v, (active v → g v = 0 ∨ g v = 4) ∧ (¬active v → g v = 2)) ∧
        ∀ a b, E a b → -2 ≤ g a - g b ∧ g a - g b ≤ 2) := by
  classical
  constructor
  · rintro ⟨f, ne, base, test⟩ path
    apply ne
    have prop : ∀ v, Connects E active s v → active v ∧ f s % 8 = f v % 8 := by
      intro v p
      induction p with
      | start h => exact ⟨h,rfl⟩
      | @step a b _ edge hb ih =>
        exact ⟨hb, ih.2.trans (same _ _ (base a ih.1) (base b hb) (test a b edge ih.1 hb))⟩
    exact (prop t path).2
  · intro no
    let g (v : V) : ℤ := if active v then (if Connects E active s v then 0 else 4) else 2
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · simp [g, hs, Connects.start (E := E) hs]
    · simp [g, ht, no]
    · intro v
      unfold g
      split_ifs <;> simp_all only [or_true, true_or, not_true_eq_false, implies_true,
        false_implies, and_self]
    · intro a b ab
      have l (p : Connects E active s a) (hb : active b) := Connects.step p ab hb
      have r (p : Connects E active s b) (ha : active a) := Connects.step p (sym a b ab) ha
      unfold g
      split_ifs <;> first | omega | solve_by_elim

/-- Odd connector at height -5 or -7 between even terminals with
heights -4-g. The central vertex at height -6 accepts either connector. -/
theorem connector (a b : ℤ) (ha : a = 0 ∨ a = 2 ∨ a = 4)
    (hb : b = 0 ∨ b = 2 ∨ b = 4) (hl : -2 ≤ a-b) (hu : a-b ≤ 2) :
    ∃ z : ℤ, (z = -5 ∨ z = -7) ∧
      ((-4-a)-z = 1 ∨ (-4-a)-z = -1) ∧ ((-4-b)-z = 1 ∨ (-4-b)-z = -1) := by
  refine ⟨if a = 4 ∨ b = 4 then -7 else -5, ?_⟩
  split <;> omega

end WindingNetwork
