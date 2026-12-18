import Mathlib.Data.Fintype.Basic

namespace GSD.B06.FanoShadows

/-- Points 0,...,6 label the nonzero three-bit vectors 1,...,7 respectively. -/
abbrev Point := Fin 7
abbrev Line := Point × Point × Point
def lines : List Line :=
  [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
def onLine (t : Line) (v : Point) : Bool := t.1 == v || t.2.1 == v || t.2.2 == v

/-- Finite alignment between the displayed seven lines and the archival
nonzero-three-bit-vector definition; no untested hand-coded incidence choice. -/
theorem line_table_exact : ∀ (i j k : Point), i ≠ j → j ≠ k → i ≠ k →
  lines.any (fun t => onLine t i && onLine t j && onLine t k) =
  (((BitVec.ofNat 3 (i.val+1)) ^^^ (BitVec.ofNat 3 (j.val+1))) ==
   BitVec.ofNat 3 (k.val+1)) := by decide

def avoids (x : Point → Bool) (v : Bool) : Bool :=
  lines.all (fun (i,j,k) => !(x i == v && x j == v && x k == v))
def fill (d : Bool) (i j : Point) (a b : Bool) (k : Point) : Bool :=
  if k = i then a else if k = j then b else d

/-- Each side extends every possible two-coordinate observation. The completions
may differ, and the witnesses are explicit (fill with the other color). -/
theorem both_pair_shadows_full : ∀ (i j : Point), i ≠ j → ∀ (a b v : Bool),
  let x := fill (!v) i j a b
  x i = a ∧ x j = b ∧ avoids x v = true := by decide

/-- Unlike the pair shadows, the two whole relations have empty intersection. -/
theorem joint_empty (x : Point → Bool) : ¬ (avoids x true = true ∧ avoids x false = true) := by
  intro h
  have h' : ∀ a b c d e f g : Bool,
    ¬ ([ (a,b,c),(a,d,e),(a,f,g),(b,d,f),(b,e,g),(c,d,g),(c,e,f) ].all
      (fun (i,j,k) => !(i == true && j == true && k == true)) = true ∧
       [ (a,b,c),(a,d,e),(a,f,g),(b,d,f),(b,e,g),(c,d,g),(c,e,f) ].all
      (fun (i,j,k) => !(i == false && j == false && k == false)) = true) := by decide
  exact h' (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) h

end GSD.B06.FanoShadows
