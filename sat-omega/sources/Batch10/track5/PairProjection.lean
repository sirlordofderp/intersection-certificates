namespace SAT.B10.PairProjection
abbrev Pair := Bool × Bool
def triple (a b c : Pair) : Pair :=
  (xor (xor a.1 b.1) c.1, xor (xor a.2 b.2) c.2)
def affineClosed (S : Pair → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → S (triple x y z)

theorem missing_corner {S : Pair → Prop} (closed : affineClosed S)
    (sound : ¬ S (false,false)) (h01 : S (false,true)) (h10 : S (true,false)) :
    ¬ S (true,true) := by
  intro bad
  exact sound (closed _ _ _ h01 h10 bad)

theorem uncovered_edge_fibre {S : Pair → Prop} (closed : affineClosed S)
    (sound : ¬ S (false,false))
    (leftNotPinned : ∃ b, S (false,b)) (rightNotPinned : ∃ a, S (a,false)) :
    ∀ a b, S (a,b) ↔ a ≠ b := by
  obtain ⟨v,hv⟩ := leftNotPinned
  obtain ⟨u,hu⟩ := rightNotPinned
  cases v with
  | false => exact False.elim (sound hv)
  | true =>
    cases u with
    | false => exact False.elim (sound hu)
    | true =>
      have nod := missing_corner closed sound hv hu
      intro a b
      cases a <;> cases b <;> simp [sound,hv,hu,nod]
end SAT.B10.PairProjection
