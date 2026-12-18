import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace GSD.B07.EditInvariant
abbrev X (n : Nat) := Fin n → Bool × Bool
def syndrome {n} (x : X n) (i : Fin n) : Bool := Bool.xor (x i).1 (x i).2
def act {n} (b : Bool) (x : X n) : X n :=
  fun i => if b then (syndrome x i,false) else (false,syndrome x i)
def run {n} (x : X n) : List Bool → X n
  | [] => x
  | b::bs => run (act b x) bs

theorem word_invariant {n} (x : X n) (bs : List Bool) : syndrome (run x bs) = syndrome x := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    rw [run,ih]
    funext i
    cases b <;> cases h : syndrome x i <;> simp [syndrome,act,syndrome] at h ⊢ <;> simp_all

def Reach {n} (x : X n) : Prop := ∃ bs, run x bs = fun _ => (false,false)

theorem reach_iff {n} (x : X n) : Reach x ↔ ∀ i, (x i).1 = (x i).2 := by
  constructor
  · rintro ⟨bs,e⟩ i
    have h := congrFun (word_invariant x bs) i
    rw [e] at h
    change false = Bool.xor (x i).1 (x i).2 at h
    cases v : x i with
    | mk a b => rw [v] at h; cases a <;> cases b <;> first | rfl | cases h
  · intro h
    refine ⟨[true], ?_⟩
    funext i
    change (syndrome x i,false) = (false,false)
    unfold syndrome
    rw [h i]
    cases (x i).2 <;> rfl

def diagEquiv (n : Nat) : {x : X n // Reach x} ≃ (Fin n → Bool) where
  toFun x i := (x.val i).1
  invFun t := ⟨fun i => (t i, t i),(reach_iff _).2 (fun _ => rfl)⟩
  left_inv x := by
    apply Subtype.ext; funext i; apply Prod.ext
    · rfl
    · exact (reach_iff x.val).1 x.property i
  right_inv _ := rfl

theorem exact_count (n : Nat) : Nat.card {x : X n // Reach x} = 2^n := by
  rw [Nat.card_congr (diagEquiv n),Nat.card_eq_fintype_card]
  simp

end GSD.B07.EditInvariant
