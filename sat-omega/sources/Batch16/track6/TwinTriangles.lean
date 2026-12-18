import Lean

/-! In two disjoint triangles, even degree two at all six vertices and six edges
    do not imply connectivity. No graph construction or search algorithm. -/
namespace SAT.B16.TwinTriangles

abbrev V := Bool × Fin 3
def vertices : List V :=
  [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]

def adj (x y : V) : Bool := (x.1 == y.1) && (x.2 != y.2)
def degree (x : V) : Nat := (vertices.filter (adj x)).length

-- Each unordered adjacent pair is counted once by the within-triangle order.
def edgeCount : Nat := (vertices.map (fun x =>
  (vertices.filter (fun y => adj x y && decide (x.2 < y.2))).length)).foldl (· + ·) 0

theorem degree_two (x : V) : degree x = 2 := by
  rcases x with ⟨b, i, hi⟩
  have H : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases H with H|H|H <;> subst i <;> cases b <;> rfl

theorem six_edges : edgeCount = 6 := rfl

inductive Path : V → V → Prop where
| nil (x : V) : Path x x
| snoc {x y z : V} : Path x y → adj y z = true → Path x z

theorem paths_stay_in_component {x y : V} (h : Path x y) : x.1 = y.1 := by
  induction h with
  | nil => rfl
  | @snoc y z _ e ih =>
    exact ih.trans (by
      rcases y with ⟨b,i⟩
      rcases z with ⟨c,j⟩
      cases b <;> cases c <;> simp_all [adj])

theorem disconnected : ¬ Path (false,0) (true,0) := by
  intro h
  have hh := paths_stay_in_component h
  contradiction

end SAT.B16.TwinTriangles
