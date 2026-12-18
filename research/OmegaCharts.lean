import Std

/- SAT-Ω C79/G1 and C80/G1, Trevor Ponto and Dots.
   The semantic interface separates an overapproximation from actual
   local attainability. Private witnesses have independent slots. -/
namespace OmegaCharts

variable {X I : Type} {U : I → Type}

/-- A shared point and a private witness per block. -/
def Model (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (x : X) (w : (i : I) → U i) : Prop :=
  shell x ∧ ∀ i, ok i x (w i)

/-- A tightening gate may use a local projection in its construction.
Only its necessary-condition property is required for preservation. -/
structure Gate (ok : (i : I) → X → U i → Prop) where
  block : I
  keep : X → Prop
  necessary : ∀ x u, ok block x u → keep x

def retain {ok : (i : I) → X → U i → Prop}
    (shell : X → Prop) (gs : List (Gate ok)) (x : X) : Prop :=
  shell x ∧ ∀ g ∈ gs, g.keep x

/-- Tighten only on the current shell. A gate need not hold outside it. -/
def tighten (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (block : I) (keep : X → Prop) (valid : ∀ x u, shell x → ok block x u → keep x) :
    Gate ok where
  block := block
  keep x := shell x → keep x
  necessary x u h hs := valid x u hs h

theorem preserves (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (gs : List (Gate ok)) (x : X) (w : (i : I) → U i) :
    Model (retain shell gs) ok x w ↔ Model shell ok x w := by
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, fun g _ => g.necessary x (w g.block) (h.2 g.block)⟩, h.2⟩

/-- A chart supplies a concrete reconstruction at every admitted point.
Completeness of the chart family is unnecessary for a positive answer. -/
structure Chart (ok : (i : I) → X → U i → Prop) (i : I) where
  admits : X → Prop
  lift : X → U i
  sound : ∀ x, admits x → ok i x (lift x)

/-- Local choices depend on the same public point. The proof returns
the actual function of reconstructed private witnesses. -/
theorem lift_point (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (gs : List (Gate ok)) (x : X) (hx : retain shell gs x)
    (pick : (i : I) → Chart ok i) (hit : ∀ i, (pick i).admits x) :
    Model shell ok x (fun i => (pick i).lift x) := by
  exact (preserves shell ok gs x _).mp ⟨hx, fun i => (pick i).sound x (hit i)⟩

/-- With final coverage, nonemptiness of the retained shell decides
feasibility. The picker may vary with the shared point. -/
theorem covered_iff (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (gs : List (Gate ok))
    (cover : ∀ x, retain shell gs x → ∀ i, ∃ c : Chart ok i, c.admits x) :
    (∃ x w, Model shell ok x w) ↔ ∃ x, retain shell gs x := by
  constructor
  · rintro ⟨x, w, h⟩
    exact ⟨x, ((preserves shell ok gs x w).mpr h).1⟩
  · rintro ⟨x,hx⟩
    let pick := fun i => Classical.choose (cover x hx i)
    exact ⟨x, _, lift_point shell ok gs x hx pick
      (fun i => Classical.choose_spec (cover x hx i))⟩

/-- Use an outer chart test to refute a block only when every actual
local witness is represented. -/
theorem disjoint_refutes (shell : X → Prop) (ok : (i : I) → X → U i → Prop)
    (gs : List (Gate ok)) (i : I) (outer : X → Prop)
    (complete : ∀ x u, retain shell gs x → ok i x u → outer x)
    (empty : ∀ x, retain shell gs x → ¬outer x) :
    ¬ ∃ x w, Model shell ok x w := by
  rintro ⟨x,w,h⟩
  have hx := ((preserves shell ok gs x w).mpr h).1
  exact empty x hx (complete x (w i) hx (h.2 i))

abbrev Point := Bool × Bool

def triple (a b c : Point) : Point :=
  (a.1 ^^ b.1 ^^ c.1, a.2 ^^ b.2 ^^ c.2)

/-- Every affine superset of a punctured binary plane contains all
four points. Closure under ternary XOR suffices. -/
theorem hull_full (p : Point) (hull : Point → Prop)
    (contains : ∀ x, x ≠ p → hull x)
    (closed : ∀ a b c, hull a → hull b → hull c → hull (triple a b c)) :
    ∀ x, hull x := by
  intro x
  by_cases h : x = p
  · subst x
    obtain ⟨i,j⟩ := p
    have ha := contains (!i,j) (by cases i <;> simp)
    have hb := contains (i,!j) (by cases j <;> simp)
    have hc := contains (!i,!j) (by cases i <;> simp)
    have hh := closed _ _ _ ha hb hc
    cases i <;> cases j <;> exact hh
  · exact contains x h

/-- Omitting any point constraint restores feasibility. -/
theorem joint_failure :
    (∀ missing : Point, ∃ x : Point, ∀ p, p ≠ missing → x ≠ p) ∧
    ¬ (∃ x : Point, ∀ p : Point, x ≠ p) := by
  constructor
  · exact fun m => ⟨m, fun _ h => Ne.symm h⟩
  · rintro ⟨x,h⟩
    exact h x rfl

end OmegaCharts
