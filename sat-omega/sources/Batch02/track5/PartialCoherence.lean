import Lean
namespace Batch02.PartialCoherence

def parity (xs : List Bool) : Bool := xs.foldr Bool.xor false

-- One mask entry per selector. The two passes must both have exactly
-- the declared length, and marked entries must coincide.
def permitted : List Bool → List Bool → List Bool → Prop
  | [], [], [] => True
  | k::ks, a::as, b::bs => (k = true → a = b) ∧ permitted ks as bs
  | _, _, _ => False

def certifies (ks : List Bool) : Prop :=
  ∀ as bs, permitted ks as bs → parity as = parity bs

theorem coherent_accepted (xs : List Bool) :
    Bool.xor (parity xs) (parity xs) = false := by cases parity xs <;> rfl

theorem zeros_permitted (ks : List Bool) :
    permitted ks (ks.map (fun _ => false)) (ks.map (fun _ => false)) := by
  induction ks with
  | nil => trivial
  | cons k ks ih => exact ⟨fun _ => rfl, ih⟩

theorem certifies_iff_full (ks : List Bool) : certifies ks ↔ false ∉ ks := by
  induction ks with
  | nil =>
    constructor
    · simp
    · intro _ a b h
      cases a <;> cases b <;> simp_all [permitted]
  | cons k ks ih =>
    cases k with
    | false =>
      constructor
      · intro hc
        let z := ks.map (fun _ => false)
        have h := hc (false::z) (true::z) ⟨by simp, zeros_permitted ks⟩
        change Bool.xor false (parity z) = Bool.xor true (parity z) at h
        cases hz : parity z <;> simp [hz] at h
      · simp
    | true =>
      constructor
      · intro hc
        have ht : certifies ks := by
          intro a b h
          have hk := hc (false::a) (false::b) ⟨fun _ => rfl, h⟩
          simpa [parity] using hk
        simpa using ih.mp ht
      · intro h a b hper
        have ht := ih.mpr (by simpa using h)
        cases a with
        | nil => cases b <;> cases hper
        | cons x a =>
          cases b with
          | nil => cases hper
          | cons y b =>
            obtain ⟨he, hr⟩ := hper
            have e := he rfl
            change Bool.xor x (parity a) = Bool.xor y (parity b)
            rw [e, ht a b hr]

theorem parity_append (xs ys : List Bool) :
    parity (xs ++ ys) = Bool.xor (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons x xs ih =>
    change Bool.xor x (parity (xs ++ ys)) = Bool.xor (Bool.xor x (parity xs)) (parity ys)
    rw [ih]
    cases x <;> cases parity xs <;> cases parity ys <;> rfl

theorem actual_two_pass_accepts (xs : List Bool) : parity (xs ++ xs) = false := by
  rw [parity_append, coherent_accepted]

theorem masked_trace_exact (ks : List Bool) :
    (∀ a b, permitted ks a b → parity (a ++ b) = false) ↔ false ∉ ks := by
  rw [← certifies_iff_full]
  constructor
  · intro h a b hp
    have t := h a b hp
    rw [parity_append] at t
    simpa using t
  · intro h a b hp
    rw [parity_append, h a b hp, coherent_accepted]
end Batch02.PartialCoherence
