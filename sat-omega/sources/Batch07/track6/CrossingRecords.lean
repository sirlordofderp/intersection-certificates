import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

namespace SATOmega.C66.CrossingRecords
-- Prefix-internal, crossing and suffix-internal edges have indices P, C and S.
variable (P C S : Type)
abbrev Half (I C : Type) := (I → Bool × Bool) × (C → Bool)
def good {I : Type} (g : I → Bool × Bool) : Prop := ∀ i, (g i).1 = (g i).2
def residual (p : Half P C) : Set (Half S C) :=
  {s | good p.1 ∧ good s.1 ∧ p.2 = s.2}
def rep {I C : Type} (v : C → Bool) : Half I C := (fun _ => (false,false), v)

theorem survives (p : Half P C) : (residual P C S p).Nonempty ↔ good p.1 := by
  constructor
  · rintro ⟨_,h⟩; exact h.1
  · intro h; exact ⟨rep p.2, h, fun _ => rfl, rfl⟩

theorem exact_language (p q : Half P C) (hp : good p.1) (hq : good q.1) :
    residual P C S p = residual P C S q ↔ p.2 = q.2 := by
  constructor
  · intro eqr
    have hm : rep p.2 ∈ residual P C S p := ⟨hp, fun _ => rfl, rfl⟩
    rw [eqr] at hm
    exact hm.2.2.symm
  · intro hc; ext z
    change (good p.1 ∧ good z.1 ∧ p.2 = z.2) ↔ (good q.1 ∧ good z.1 ∧ q.2 = z.2)
    simp [hp,hq,hc]

def Languages := {L : Set (Half S C) // (∃ p : Half P C, L = residual P C S p) ∧ L.Nonempty}

def representatives (v : C → Bool) : Languages P C S :=
  ⟨residual P C S (rep v), ⟨rep v,rfl⟩, (survives P C S _).2 (fun _ => rfl)⟩

theorem bijection : Function.Bijective (representatives P C S) := by
  constructor
  · intro v w h
    have hv := congrArg Subtype.val h
    exact (exact_language P C S (rep v) (rep w) (fun _ => rfl) (fun _ => rfl)).1 hv
  · rintro ⟨L,⟨p,rfl⟩,hn⟩
    exact ⟨p.2,Subtype.ext ((exact_language P C S (rep p.2) p (fun _ => rfl)
      ((survives P C S _).1 hn)).2 rfl)⟩

theorem exact_count [Fintype C] [Fintype (Languages P C S)] :
    Fintype.card (Languages P C S) = 2 ^ Fintype.card C := by
  classical
  let e := Equiv.ofBijective (representatives P C S) (bijection P C S)
  rw [Fintype.card_congr e.symm]
  rw [Fintype.card_fun, Fintype.card_bool]
end SATOmega.C66.CrossingRecords
