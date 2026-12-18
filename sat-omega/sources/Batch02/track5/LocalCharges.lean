import Lean

namespace Batch02.LocalCharges
local infixl:65 " ⊻ " => Bool.xor

inductive V | a | b | c | d deriving DecidableEq
structure Edges where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def face (e : Edges) : V → Bool
  | .a => e.ab ⊻ e.ac ⊻ e.ad
  | .b => e.ab ⊻ e.bc ⊻ e.bd
  | .c => e.ac ⊻ e.bc ⊻ e.cd
  | .d => e.ad ⊻ e.bd ⊻ e.cd

def total (q : V → Bool) := q .a ⊻ q .b ⊻ q .c ⊻ q .d

theorem total_faces_zero (e : Edges) : total (face e) = false := by
  rcases e with ⟨a,b,c,d,f,g⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> rfl

theorem odd_has_no_global_section (q : V → Bool) (h : total q = true) :
    ¬ ∃ e, ∀ v, face e v = q v := by
  rintro ⟨e, he⟩
  have eq : face e = q := funext he
  rw [← eq, total_faces_zero] at h
  contradiction

-- Set only the three edges incident to the omitted vertex.
def star (q : V → Bool) : V → Edges
  | .a => ⟨q .b, q .c, q .d, false, false, false⟩
  | .b => ⟨q .a, false, false, q .c, q .d, false⟩
  | .c => ⟨false, q .a, false, q .b, false, q .d⟩
  | .d => ⟨false, false, q .a, false, q .b, q .c⟩

theorem star_solves_off (q : V → Bool) (o v : V) (hv : v ≠ o) :
    face (star q o) v = q v := by
  cases o <;> cases v <;> simp_all [face, star]

theorem proper_subinstance (q : V → Bool) (s : V → Prop)
    (proper : ∃ v, ¬ s v) : ∃ e, ∀ v, s v → face e v = q v := by
  obtain ⟨o,ho⟩ := proper
  exact ⟨star q o, fun v hv => star_solves_off q o v (fun eq => ho (eq ▸ hv))⟩

-- Sample local rows by two fair bits. Four equiprobable seeds biject onto
-- the allowed parity triples (using the first two bits as the inverse).
inductive Port | first | second | third deriving DecidableEq

def row (q a b : Bool) : Port → Bool
  | .first => a
  | .second => b
  | .third => a ⊻ b ⊻ q

theorem row_exact (q a b c : Bool) :
    a ⊻ b ⊻ c = q ↔ row q a b .third = c := by
  cases q <;> cases a <;> cases b <;> cases c <;> decide

def massCount (q : Bool) (p : Port) (value : Bool) : Nat :=
  ([(false,false),(false,true),(true,false),(true,true)].filter
    (fun s => row q s.1 s.2 p == value)).length

theorem singleton_count (q : Bool) (p : Port) (v : Bool) :
    massCount q p v = 2 := by
  cases q <;> cases p <;> cases v <;> decide

theorem matching_overlap_counts (q r : Bool) (p t : Port) (v : Bool) :
    massCount q p v = massCount r t v := by rw [singleton_count, singleton_count]

end Batch02.LocalCharges
