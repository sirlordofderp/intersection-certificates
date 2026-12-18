/-
  Source: SAT-Omega80 C46/G6 "Smallest coherence failure",
  "Smallest strict affine-hull false positive"; C48/G6
  "Two exact certified repairs need not combine as intended".
  Core-only. Pointwise XOR of three is the affine heap operation over F₂.
-/
import Lean

namespace SATArchive.C46

theorem incoherent_two_reads :
    ((∃ a : Bool, a = false) ∧ (∃ b : Bool, b = true)) ∧
    ¬ (∃ x : Bool, x = false ∧ x = true) := by
  constructor
  · exact ⟨⟨false, rfl⟩, ⟨true, rfl⟩⟩
  · rintro ⟨x, rfl, h⟩
    cases h

def triple (a b c : Bool) : Bool := (a.xor b).xor c
def coordTriple {ι : Type} (a b c : ι → Bool) (i : ι) :=
  triple (a i) (b i) (c i)

def Closed {α : Type} (op : α → α → α → α) (P : α → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → P (op a b c)

def Hull {α : Type} (op : α → α → α → α) (P : α → Prop) (x : α) : Prop :=
  ∀ Q : α → Prop, Closed op Q → (∀ t, P t → Q t) → Q x

theorem hull_exact_of_closed {α : Type} {op : α → α → α → α} {P : α → Prop}
    (h : Closed op P) (x : α) : Hull op P x ↔ P x :=
  ⟨fun hx => hx P h (fun _ hp => hp), fun hp _ _ inc => inc x hp⟩

-- Every one-coordinate Boolean predicate (even the empty one) is closed.
theorem one_coordinate_closed (P : Bool → Prop) : Closed triple P := by
  intro a b c ha hb hc
  cases a <;> cases b <;> cases c <;> first | exact ha | exact hb | exact hc

private theorem triple_aab (a b : Bool) : triple a a b = b := by
  cases a <;> cases b <;> rfl
private theorem triple_aba (a b : Bool) : triple a b a = b := by
  cases a <;> cases b <;> rfl
private theorem triple_baa (a b : Bool) : triple b a a = b := by
  cases a <;> cases b <;> rfl

private theorem aab {ι : Type} (u v : ι → Bool) : coordTriple u u v = v :=
  funext fun i => triple_aab (u i) (v i)
private theorem aba {ι : Type} (u v : ι → Bool) : coordTriple u v u = v :=
  funext fun i => triple_aba (u i) (v i)
private theorem baa {ι : Type} (u v : ι → Bool) : coordTriple v u u = v :=
  funext fun i => triple_baa (u i) (v i)

-- One or two points in ANY Boolean cube have no affine-hull ghosts.
theorem two_points_closed {ι : Type} (u v : ι → Bool) :
    Closed coordTriple (fun x => x = u ∨ x = v) := by
  intro a b c ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [aab, aba, baa, true_or, or_true]

abbrev B2 := Bool × Bool
def t2 (a b c : B2) : B2 := (triple a.1 b.1 c.1, triple a.2 b.2 c.2)
def prefixSet (x : B2) := x ≠ (true,true)
def suffixSet (x : B2) := x = (true,true)

theorem marginals_full :
    (∀ i : Bool, ∃ x : B2, prefixSet x ∧ x.1 = i) ∧
    (∀ i : Bool, ∃ x : B2, prefixSet x ∧ x.2 = i) := by
  constructor
  · intro i; refine ⟨(i,false), ?_, rfl⟩; intro h; cases h
  · intro i; refine ⟨(false,i), ?_, rfl⟩; intro h; cases h

theorem hull_ghost : Hull t2 prefixSet (true,true) := by
  intro Q h inc
  exact h (false,false) (false,true) (true,false)
    (inc _ (by unfold prefixSet; decide)) (inc _ (by unfold prefixSet; decide)) (inc _ (by unfold prefixSet; decide))

theorem affine_join_false_positive :
    (∃ x, Hull t2 prefixSet x ∧ suffixSet x) ∧
    ¬ (∃ x, prefixSet x ∧ suffixSet x) :=
  ⟨⟨(true,true),hull_ghost,rfl⟩, fun ⟨_, hp, hs⟩ => hp hs⟩

end SATArchive.C46

namespace SATArchive.C48

abbrev B2 := Bool × Bool
def F (x : B2) := x.1 = x.2
def Rx (_ : B2) : B2 := (true,true)
def Ry (_ : B2) : B2 := (false,false)

theorem maps_original : ∀ x, F x → (F (Rx x) ∧ (Rx x).1 = true) ∧
      (F (Ry x) ∧ (Ry x).2 = false) :=
  fun _ _ => ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem last_pin_undoes_first (x : B2) :
    (F (Ry (Rx x)) ∧ (Ry (Rx x)).1 ≠ true) ∧
    (F (Rx (Ry x)) ∧ (Rx (Ry x)).2 ≠ false) := by simp [F, Rx, Ry]

theorem simultaneous_target_empty : ¬ ∃ x : B2, F x ∧ x.1 = true ∧ x.2 = false := by
  rintro ⟨x, h, hx, hy⟩
  change x.1 = x.2 at h
  rw [hx,hy] at h
  cases h

-- Only the domain/codomain correctness assertion, not an algorithmic cost bound.
def Repairs {α : Type} (P Q : α → Prop) (r : α → α) := ∀ x, P x → Q (r x)
theorem actual_residual_composition {α : Type} {P Q R : α → Prop} {f g : α → α}
    (hPQ : Repairs P Q f) (hQR : Repairs Q R g) : Repairs P R (g ∘ f) :=
  fun x hx => hQR (f x) (hPQ x hx)

end SATArchive.C48

-- Inspect dependencies of each exported statement.
#print axioms SATArchive.C46.incoherent_two_reads
#print axioms SATArchive.C46.hull_exact_of_closed
#print axioms SATArchive.C46.one_coordinate_closed
#print axioms SATArchive.C46.two_points_closed
#print axioms SATArchive.C46.marginals_full
#print axioms SATArchive.C46.hull_ghost
#print axioms SATArchive.C46.affine_join_false_positive
#print axioms SATArchive.C48.maps_original
#print axioms SATArchive.C48.last_pin_undoes_first
#print axioms SATArchive.C48.simultaneous_target_empty
#print axioms SATArchive.C48.actual_residual_composition
