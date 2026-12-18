/- C48/G6 line 8: the two layers of an affine Boolean output differ by a
constant, so an identically zero first layer forces a constant second layer.
This models only one output coordinate and the resulting obstruction. -/
namespace SAT.B10.LayerRigidity

def constantDifference {X : Type} (f : Bool → X → Bool) (c : Bool) : Prop :=
  ∀ x, f true x = xor (f false x) c

theorem constant_layer {X : Type} {f : Bool → X → Bool} {c : Bool}
    (hf : constantDifference f c) (hz : ∀ x, f false x = false) (x : X) :
    f true x = c := by
  rw [hf x, hz x]; cases c <;> rfl

theorem no_constant_product : ¬ ∃ c : Bool, ∀ r s : Bool, c = (r && s) := by
  intro ⟨c,h⟩
  have e := (h false false).symm.trans (h true true)
  exact Bool.noConfusion e

theorem no_fallback {f : Bool → (Bool × Bool) → Bool} {c : Bool}
    (hf : constantDifference f c) (hz : ∀ x, f false x = false) :
    ¬ ∀ r s : Bool, f true (r,s) = (r && s) := by
  intro hp; apply no_constant_product; refine ⟨c, ?_⟩
  intro r s; exact (constant_layer hf hz (r,s)).symm.trans (hp r s)

end SAT.B10.LayerRigidity
