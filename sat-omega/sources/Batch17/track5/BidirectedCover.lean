/- A graph-only negative observation from C27/G6. No algorithm. -/
namespace SAT.B17.BidirectedCover

/-- Nonempty oriented walks; in particular there is no reflexivity constructor. -/
inductive Walk {V : Type} (R : V → V → Prop) : V → V → Prop where
  | edge {x y} : R x y → Walk R x y
  | more {x y z} : Walk R x y → R y z → Walk R x z

def Retained {V : Type} (E : V → V → Prop) (removed : V → Prop) (x y : V) : Prop :=
  E x y ∧ ¬ removed x ∧ ¬ removed y

def Acyclic {V : Type} (R : V → V → Prop) : Prop := ∀ x, ¬ Walk R x x

def Covers {V : Type} (E : V → V → Prop) (removed : V → Prop) : Prop :=
  ∀ x y, E x y → removed x ∨ removed y

/-- A surviving undirected edge in the bidirected presentation witnesses a return walk. -/
theorem edge_forces_return {V : Type} {E : V → V → Prop} {removed : V → Prop}
    (sym : ∀ x y, E x y → E y x) {x y : V} (h : Retained E removed x y) :
    Walk (Retained E removed) x x :=
  .more (.edge h) ⟨sym _ _ h.1, h.2.2, h.2.1⟩

/-- Hitting every nonempty return walk is exactly the vertex-cover requirement
    for a symmetric edge relation. Neither minimum search nor a SAT decision is asserted. -/
theorem retained_acyclic_iff_cover {V : Type} (E : V → V → Prop) (removed : V → Prop)
    (sym : ∀ x y, E x y → E y x) : Acyclic (Retained E removed) ↔ Covers E removed := by
  constructor
  · intro ac x y e
    by_cases hx : removed x
    · exact Or.inl hx
    · by_cases hy : removed y
      · exact Or.inr hy
      · exact False.elim (ac x (edge_forces_return sym (y := y) ⟨e,hx,hy⟩))
  · intro cov x w
    have noEdge : ∀ a b, ¬ Retained E removed a b := by
      intro a b h
      exact (cov _ _ h.1).elim h.2.1 h.2.2
    cases w with
    | edge e => exact noEdge _ _ e
    | more _ e => exact noEdge _ _ e

end SAT.B17.BidirectedCover
