import Std

/- Independent formal check of the semantic step in SAT-Omega C76/G3.
After the public context and all other private coordinates are fixed,
a row is (active, residual). It asks active AND y = residual. -/
namespace OmegaProjection

abbrev Row := Bool × Bool

def holds (rows : List Row) (y : Bool) : Prop :=
  ∀ r ∈ rows, (r.1 && y) = r.2

def pivot : List Row → Bool
  | [] => false
  | (a, b) :: rest => if a then b else pivot rest

/-- An active column forces a unique value. An inactive column is free. -/
theorem forced_or_free (rows : List Row) (y : Bool) (ok : holds rows y) :
    pivot rows = y ∨ (pivot rows = false ∧ ∀ z, holds rows z) := by
  induction rows with
  | nil => exact .inr ⟨rfl, by simp [holds]⟩
  | cons r rs ih =>
    obtain ⟨a, b⟩ := r
    have head := ok (a,b) (by simp)
    have tail : holds rs y := fun r hr => ok r (List.mem_cons_of_mem _ hr)
    cases a with
    | true =>
      left
      simpa [pivot] using head.symm
    | false =>
      rcases ih tail with h | ⟨h, all⟩
      · left
        simpa [pivot] using h
      · right
        refine ⟨by simpa [pivot] using h, ?_⟩
        intro z r hr
        rcases List.mem_cons.mp hr with rfl | ht
        · exact head
        · exact all z r ht

/-- Substitute into all rows, including inconsistent inactive rows. -/
theorem projection (rows : List Row) :
    (∃ y, holds rows y) ↔ holds rows (pivot rows) := by
  constructor
  · rintro ⟨y, hy⟩
    rcases forced_or_free rows y hy with h | ⟨_, all⟩
    · rwa [h]
    · exact all _
  · exact fun h => ⟨_, h⟩

/-- Compose a projected witness map with one more elimination.
The next decoder covers feasibility, without having to retain every solution. -/
theorem compose_lift {X S : Type} (rows : X → List Row) (decode : S → X)
    (cover : (∃ x, holds (rows x) (pivot (rows x))) →
      ∃ s, holds (rows (decode s)) (pivot (rows (decode s)))) :
    (∃ x y, holds (rows x) y) ↔
      ∃ s, holds (rows (decode s)) (pivot (rows (decode s))) := by
  constructor
  · rintro ⟨x,y,h⟩
    exact cover ⟨x, (projection _).mp ⟨y,h⟩⟩
  · rintro ⟨s,h⟩
    exact ⟨decode s, _, h⟩

end OmegaProjection
