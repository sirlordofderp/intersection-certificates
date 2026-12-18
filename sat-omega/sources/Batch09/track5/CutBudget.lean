import Mathlib.Data.Finset.Card

namespace SAT.B09.CutBudget
variable {V E : Type} [DecidableEq E]
def uniform (endpts : E → V × V) (D : Finset E) : Prop :=
  ∀ b : Bool, ∃ y : V → Bool, ∀ e ∈ D, Bool.xor (y (endpts e).1) (y (endpts e).2) = b
def cut (endpts : E → V × V) (G : Finset E) (y : V → Bool) : Finset E :=
  G.filter (fun e => Bool.xor (y (endpts e).1) (y (endpts e).2) = true)

theorem uniform_iff_cut_subset (p : E → V × V) (D G : Finset E) (hDG : D ⊆ G) :
    uniform p D ↔ ∃ y : V → Bool, D ⊆ cut p G y := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h true
    exact ⟨y, fun _ he => Finset.mem_filter.mpr ⟨hDG he, hy _ he⟩⟩
  · rintro ⟨y,hy⟩ b
    cases b
    · exact ⟨fun _ => false, fun _ _ => rfl⟩
    · exact ⟨y, fun _ he => (Finset.mem_filter.mp (hy he)).2⟩

theorem attained_budget_iff_cut (p : E → V × V) (G : Finset E) (k : Nat) :
    (∃ D : Finset E, D ⊆ G ∧ uniform p D ∧ k ≤ D.card) ↔
    ∃ y : V → Bool, k ≤ (cut p G y).card := by
  constructor
  · rintro ⟨D,hDG,h,hk⟩
    obtain ⟨y,hy⟩ := (uniform_iff_cut_subset p D G hDG).mp h
    exact ⟨y, Nat.le_trans hk (Finset.card_le_card hy)⟩
  · rintro ⟨y,hy⟩
    have hg : cut p G y ⊆ G := fun _ he => (Finset.mem_filter.mp he).1
    exact ⟨cut p G y, hg, (uniform_iff_cut_subset p _ G hg).mpr ⟨y, fun _ he => he⟩, hy⟩

end SAT.B09.CutBudget
