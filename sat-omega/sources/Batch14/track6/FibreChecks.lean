import Lean

namespace SAT.B14.FibreChecks

-- C78 G6, lines 4–9. A context-indexed table is given, not inferred.
-- This file makes no complexity, algorithmic, or circuit-synthesis claim.
variable {X : Type}

def flip (f : X → Bool) (p : X × Bool) : X × Bool :=
  (p.1, Bool.xor p.2 (f p.1))

def erase (f : X → Bool) (p : X × Bool) : X × Bool :=
  (p.1, if f p.1 then false else p.2)

theorem flip_twice (f : X → Bool) (p : X × Bool) :
    flip f (flip f p) = p := by
  rcases p with ⟨x,b⟩
  cases b <;> cases h : f x <;> simp [flip,h]

theorem identity_inverse_iff (f : X → Bool) :
    (∀ p, flip f p = p) ↔ ∀ x, f x = false := by
  constructor
  · intro h x
    have k := congrArg Prod.snd (h (x,false))
    cases e : f x <;> simp_all [flip]
  · intro h p
    rcases p with ⟨x,b⟩
    cases b <;> simp [flip,h]

theorem collision_on_true (f : X → Bool) {x : X} (h : f x = true) :
    (x,false) ≠ (x,true) ∧ erase f (x,false) = erase f (x,true) := by
  simp [erase,h]

theorem erase_injective_iff (f : X → Bool) :
    (∀ a b, erase f a = erase f b → a = b) ↔ ∀ x, f x = false := by
  constructor
  · intro inj x
    cases h : f x with
    | false => rfl
    | true =>
      obtain ⟨ne,eq⟩ := collision_on_true f h
      exact (ne (inj _ _ eq)).elim
  · intro h a b eq
    rcases a with ⟨x,u⟩
    rcases b with ⟨y,v⟩
    simpa [erase,h] using eq

end SAT.B14.FibreChecks
