import Lean

/- C76/G6: each index has two named variables. The two predicates in Local
   correspond literally to the two clauses (x∨y) and (¬x∨¬y). -/
namespace Omega.C76.EquivariantChoice

def Local (p : Bool × Bool) : Prop :=
  (p.1 = true ∨ p.2 = true) ∧ (p.1 = false ∨ p.2 = false)

def Model (v : I → Bool × Bool) := ∀ i, Local (v i)

def exchange (b : Bool) (p : Bool × Bool) :=
  if b then (p.2, p.1) else p

def act (m : I → Bool) (v : I → Bool × Bool) := fun i => exchange (m i) (v i)

private theorem represent (p : Bool × Bool) (h : Local p) : p = (p.1, !p.1) := by
  rcases p with ⟨x,y⟩; cases x <;> cases y <;> simp_all [Local]

theorem encode_decode (v : I → Bool × Bool) (h : Model v) :
    (fun i => ((v i).1, !(v i).1)) = v := funext fun i => (represent _ (h i)).symm

theorem bitwords_are_models (w : I → Bool) : Model (fun i => (w i, !(w i))) := by
  intro i; change Local (w i, !(w i)); cases w i <;> simp [Local]

theorem action_preserves_source (m : I → Bool) (v : I → Bool × Bool) :
    Model (act m v) ↔ Model v := by
  have h (i : I) : Local (exchange (m i) (v i)) ↔ Local (v i) := by
    obtain ⟨x,y⟩ := v i; cases x <;> cases y <;> cases m i <;> simp [Local, exchange]
  exact ⟨fun a i => (h i).mp (a i), fun a i => (h i).mpr (a i)⟩

theorem transitivity (v w : I → Bool × Bool) (hv : Model v) (hw : Model w) :
    ∃ m, act m v = w := by
  refine ⟨fun i => decide ((v i).1 ≠ (w i).1), funext fun i => ?_⟩
  change exchange _ (v i) = w i
  generalize he : v i = p
  generalize hf : w i = q
  have h1 := hv i; have h2 := hw i
  rw [he] at h1; rw [hf] at h2
  rcases p with ⟨x,y⟩; rcases q with ⟨z,t⟩
  cases x <;> cases y <;> cases z <;> cases t <;> simp_all [exchange, Local]

theorem invariant_nonempty_has_all (R : (I → Bool × Bool) → Prop)
    (stable : ∀ m v, Model v → R v → R (act m v))
    (nonempty : ∃ v, Model v ∧ R v) : ∀ w, Model w → R w := by
  obtain ⟨v,hv,hr⟩ := nonempty
  intro w hw; obtain ⟨m,em⟩ := transitivity v w hv hw
  rw [← em]; exact stable m v hv hr

theorem no_fixed_model (i : I) (v : I → Bool × Bool) (hv : Model v) :
    ¬ (∀ m, act m v = v) := by
  intro fixed
  have e := congrFun (fixed fun _ => true) i
  change exchange true (v i) = v i at e
  have h := hv i
  generalize he : v i = p at e h
  rcases p with ⟨x,y⟩; cases x <;> cases y <;> simp_all [Local,exchange]

end Omega.C76.EquivariantChoice
