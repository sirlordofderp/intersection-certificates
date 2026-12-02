import AffineShortfall

/-! Existential elimination on the two points of a binary fiber. -/
namespace AffineElimination

section Fiber
variable {X I : Type*} (flip : X → X) (bad : I → X → Prop)

def Cross (i j : I) : Prop := ∀ y, bad i y → bad j (flip y)

/-- Exact two-endpoint obstruction; this also applies to crossing scopes. -/
theorem lift_iff (x : X) :
    ((∀ i, ¬ bad i x) ∨ (∀ j, ¬ bad j (flip x))) ↔
      ¬ ∃ i j, bad i x ∧ bad j (flip x) := by
  classical
  grind

/-- Every full two-point obstruction is represented by the image of one
original flat when active cross-pairs have the parent-containment property. -/
theorem inherited_fibers (inv : Function.Involutive flip)
    (pair : ∀ i j x, bad i x → bad j (flip x) →
      Cross flip bad i i ∨ Cross flip bad j j ∨
      Cross flip bad i j ∨ Cross flip bad j i) (x : X) :
    (∃ i j, bad i x ∧ bad j (flip x)) ↔
      ∃ i, (∃ j, Cross flip bad i j) ∧ (bad i x ∨ bad i (flip x)) := by
  constructor
  · rintro ⟨i,j,hi,hj⟩
    rcases pair i j x hi hj with h | h | h | h
    · exact ⟨i, ⟨i,h⟩, Or.inl hi⟩
    · exact ⟨j, ⟨j,h⟩, Or.inr hj⟩
    · exact ⟨i, ⟨j,h⟩, Or.inl hi⟩
    · exact ⟨j, ⟨i,h⟩, Or.inr hj⟩
  · rintro ⟨i,⟨j,h⟩,hi | hi⟩
    · exact ⟨i,j,hi,h x hi⟩
    · exact ⟨j,i,by simpa [inv x] using h (flip x) hi,hi⟩
end Fiber

section Linear
variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

/-- A single crossing point plus inclusion of kernels implies containment of
the whole translated affine flat. The number of defining equations is arbitrary. -/
theorem crossing_containment (A : V →ₗ[K] W) (B : V →ₗ[K] Z)
    (h : LinearMap.ker A ≤ LinearMap.ker B) (x d : V) (a : W) (b : Z)
    (ha : A x = a) (hb : B (x+d) = b) :
    ∀ y, A y = a → B (y+d) = b := by
  intro y hy
  have hker : y-x ∈ LinearMap.ker A := by simp [LinearMap.mem_ker, hy, ha]
  have heq : B y = B x := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using h hker)
  simpa [map_add, heq] using hb

variable {I : Type*}
def NestedStep (S : I → Submodule K V) (A B : Submodule K V) : Prop :=
  ∀ i j, ¬ S i ⊓ A ≤ B → ¬ S j ⊓ A ≤ B →
    S i ⊓ A ≤ S j ⊓ A ∨ S j ⊓ A ≤ S i ⊓ A

/-- A valid nested flag restricts to every subspace. Intersect each stage
with H and drop repeated stages; hence a greedy valid first step is safe. -/
theorem nestedStep_restrict (S : I → Submodule K V) (A B H : Submodule K V)
    (h : NestedStep S A B) : NestedStep S (A ⊓ H) (B ⊓ H) := by
  intro i j hi hj
  have active (k : I) (hk : ¬ S k ⊓ (A ⊓ H) ≤ B ⊓ H) : ¬ S k ⊓ A ≤ B := by
    intro hin
    apply hk
    rw [← inf_assoc]
    exact inf_le_inf_right H hin
  rcases h i j (active i hi) (active j hj) with hij | hji
  · exact Or.inl (by simpa only [← inf_assoc] using inf_le_inf_right H hij)
  · exact Or.inr (by simpa only [← inf_assoc] using inf_le_inf_right H hji)
end Linear
end AffineElimination
