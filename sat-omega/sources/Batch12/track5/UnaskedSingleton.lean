import Mathlib.Tactic.Basic
namespace SAT.B12.UnaskedSingleton

-- Two possible black-box response predicates. No source syntax, search method,
-- codeword representation or construction is used in these results.
def emptyReply {α : Type} (_ : α) : Prop := False
def singletonReply {α : Type} (x y : α) : Prop := y = x
def agreesOn {α : Type} (asked : α → Prop) (u v : α → Prop) : Prop :=
  ∀ y, asked y → (u y ↔ v y)

theorem indistinguishable_iff_unasked {α : Type} (asked : α → Prop) (x : α) :
    agreesOn asked emptyReply (singletonReply x) ↔ ¬ asked x := by
  constructor
  · intro h hx
    exact (h x hx).mpr rfl
  · intro hn y hy
    constructor
    · intro e; exact False.elim e
    · intro e; exact hn (e ▸ hy)

theorem all_candidates_needed {α : Type} (asked : α → Prop)
    (distinguishes : ∀ x, ¬ agreesOn asked emptyReply (singletonReply x)) :
    ∀ x, asked x := by
  intro x
  apply Classical.byContradiction
  intro hn
  exact distinguishes x ((indistinguishable_iff_unasked asked x).mpr hn)

end SAT.B12.UnaskedSingleton
