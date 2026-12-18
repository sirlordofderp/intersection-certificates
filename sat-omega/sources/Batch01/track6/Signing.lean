import Lean

/- C75 G5, "Distinct signing barrier: reusable determinant signs".
False = positive and true = negative. Enumerate Leibniz expansion by removing
one column per row; skipping a column flips the cofactor sign. -/
namespace C75.Signing

/-- Delete one selected column from an ordered set, keeping position parity. -/
inductive Pick : List Nat → Nat → List Nat → Bool → Prop where
  | first (j : Nat) (s : List Nat) : Pick (j :: s) j s false
  | later (i : Nat) {s t j p} : Pick s j t p →
       Pick (i :: s) j (i :: t) (!p)

/-- The signed expansion terms for rows starting at r and columns s in order. -/
inductive Term (a : Nat → Nat → Bool) : Nat → List Nat → Bool → Prop where
  | empty (r) : Term a r [] false
  | cons {r s t j p v} : Pick s j t p → Term a (r+1) t v →
       Term a r s (Bool.xor p (Bool.xor (a r j) v))

theorem prefixTail (a : Nat → Nat → Bool) (r : Nat) (cols : List Nat) :
    ∃ v, Term a r cols v := by
  induction cols generalizing r with
  | nil => exact ⟨_, .empty _⟩
  | cons h t ih =>
    obtain ⟨v,hv⟩ := ih (r+1)
    exact ⟨_, .cons (.first _ _) hv⟩

/-- The sum modulo two of the six 3×3 signs is odd: each edge appears twice;
three of the six terms have odd sign before applying edge signs. -/
def u (x y z t : Bool) := Bool.xor x (Bool.xor y (Bool.xor z t))

theorem signObstruction (a b c d e f g h i t w : Bool)
    (h1 : u a e i t = w)
    (h2 : Bool.xor a (!(Bool.xor f (Bool.xor h t))) = w)
    (h3 : Bool.not (u b d i t) = w)
    (h4 : Bool.not (Bool.xor b (Bool.not (Bool.xor f (Bool.xor g t)))) = w)
    (h5 : u c d h t = w)
    (h6 : Bool.xor c (!(Bool.xor e (Bool.xor g t))) = w) : False := by
  -- Six equalities, eleven Boolean values, finite sign algebra only.
  revert h1 h2 h3 h4 h5 h6
  revert w t i h g f e d c b a
  decide

/-- No signing of any complete bipartite matrix containing three leading
columns can make all its determinant expansion terms have one sign. -/
theorem noCoherentSigning (a : Nat → Nat → Bool) (r j k l : Nat)
    (s : List Nat) (w : Bool) :
    ¬ (∀ v, Term a r (j::k::l::s) v → v = w) := by
  intro huw
  obtain ⟨t,ht⟩ := prefixTail a (r+3) s
  have t1 := huw _ (.cons (.first _ _) (.cons (.first _ _) (.cons (.first _ _) ht)))
  have t2 := huw _ (.cons (.first _ _) (.cons (.later _ (.first _ _)) (.cons (.first _ _) ht)))
  have t3 := huw _ (.cons (.later _ (.first _ _)) (.cons (.first _ _) (.cons (.first _ _) ht)))
  have t4 := huw _ (.cons (.later _ (.first _ _)) (.cons (.later _ (.first _ _)) (.cons (.first _ _) ht)))
  have t5 := huw _ (.cons (.later _ (.later _ (.first _ _))) (.cons (.first _ _) (.cons (.first _ _) ht)))
  have t6 := huw _ (.cons (.later _ (.later _ (.first _ _))) (.cons (.later _ (.first _ _)) (.cons (.first _ _) ht)))
  apply signObstruction (a r j) (a r k) (a r l)
    (a (r+1) j) (a (r+1) k) (a (r+1) l)
    (a (r+2) j) (a (r+2) k) (a (r+2) l) t w
  all_goals simp_all [u, Bool.xor]

/-- The preceding lemma specialized to the usual increasing column order of
the complete matrix of size k+3: 0,1,2,3,...,k+2. -/
theorem completeBipartite_no_signing (k : Nat) :
    ¬ ∃ a : Nat → Nat → Bool, ∃ w, ∀ v,
      Term a 0 (0::1::2::((List.range k).map (· + 3))) v → v = w := by
  rintro ⟨a,w,h⟩
  exact noCoherentSigning a 0 0 1 2 _ w h

#print axioms prefixTail
#print axioms signObstruction
#print axioms noCoherentSigning
#print axioms completeBipartite_no_signing
end C75.Signing
