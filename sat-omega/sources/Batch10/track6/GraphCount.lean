import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
/- C70 G6, counting step: graphs preserve the entire table of basis images. -/
namespace SAT.B10.GraphCount

def graph {I V : Type*} (f : I → V) : Set (I × V) := {p | p.2 = f p.1}

theorem same_graph_iff {I V : Type*} (f g : I → V) : graph f = graph g ↔ f = g := by
  constructor
  · intro eq; funext i
    have h : (i, f i) ∈ graph f := rfl
    rw [eq] at h
    exact h
  · intro e; rw [e]

theorem basis_images_count (k : Nat) :
    Fintype.card (Fin k → (Fin k → Bool)) = 2^(k*k) := by
  simp [Fintype.card_fun, pow_mul]

theorem distinct_image_graphs (k : Nat) :
    Function.Injective (graph (I := Fin k) (V := Fin k → Bool)) :=
  fun {f g} h => (same_graph_iff f g).mp h

end SAT.B10.GraphCount
