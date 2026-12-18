namespace SAT.B09.TagJoin

abbrev Tag := Bool × Bool
def tagJoin (u v : Tag) : Tag := (u.1 || v.1, u.2 || v.2)
def allowed {X : Type} (D : X → Prop) (a : Tag) (x : X) : Prop :=
  (a.1 = true ∧ a.2 = true) → D x
def joinClosed {X : Type} (D : X → Prop) (join : X → X → X) : Prop :=
  ∀ a b x y, allowed D a x → allowed D b y → allowed D (tagJoin a b) (join x y)

theorem tagged_nonempty {X : Type} (D : X → Prop) (x : X) : allowed D (false,false) x := by
  intro h
  cases h.1

theorem closure_iff_total {X : Type} (D : X → Prop) (join : X → X → X)
    (idem : ∀ x, join x x = x) : joinClosed D join ↔ ∀ x, D x := by
  constructor
  · intro h x
    have a : allowed D (true,false) x := by intro h'; cases h'.2
    have b : allowed D (false,true) x := by intro h'; cases h'.1
    have e := h (true,false) (false,true) x x a b ⟨rfl,rfl⟩
    exact idem x ▸ e
  · intro h a b x y _ _
    exact fun _ => h (join x y)

theorem omitted_diagonal_witness {X : Type} (D : X → Prop) (x : X) (hx : ¬ D x) :
    allowed D (true,false) x ∧ allowed D (false,true) x ∧
    ¬ allowed D (tagJoin (true,false) (false,true)) x := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h.2
  · intro h; cases h.1
  · intro h; exact hx (h ⟨rfl,rfl⟩)

end SAT.B09.TagJoin
