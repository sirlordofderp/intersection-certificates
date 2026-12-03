import NormContraction

namespace PfaffianSlice

variable {K I : Type*} [Field K]

/-- The signed four-index Pfaffian vanishes on every decomposable two-form. -/
theorem decomposable_pfaffian (u v : I → K) (i j k l : I) :
    let b := fun p q => u p * v q - u q * v p
    b i j * b k l - b i k * b j l + b i l * b j k = 0 := by
  dsimp
  ring

/-- Under congruence, the diagonal of a symmetric moment matrix transforms
by the squared entries of the change of coordinates, including over extensions. -/
theorem congruence_diagonal [CharP K 2] (s : Finset I) (t : I → K)
    (X : I → I → K) (symm : ∀ a b, X a b = X b a) :
    (∑ a ∈ s, ∑ b ∈ s, t a * X a b * t b) = ∑ a ∈ s, t a ^ 2 * X a a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    simp only [Finset.sum_insert hp, Finset.sum_add_distrib]
    rw [ih]
    have cross : (∑ i ∈ s, t i * X i p * t p) = ∑ i ∈ s, t p * X p i * t i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [symm i p]
      ring
    rw [cross]
    have cancel := CharTwo.add_self_eq_zero (∑ i ∈ s, t p * X p i * t i)
    linear_combination cancel

/-- If a coefficient code omits every coordinate axis then a diagonal moment
matrix with columns in that code must vanish. -/
theorem diagonal_code_vanish [DecidableEq I] (C : Submodule K (I → K))
    (noAxis : ∀ j : I, (fun i => if i = j then (1 : K) else 0) ∉ C)
    (Y : I → I → K) (columns : ∀ j, (fun i => Y i j) ∈ C)
    (off : ∀ i j, i ≠ j → Y i j = 0) : ∀ i j, Y i j = 0 := by
  intro i j
  by_cases eq : i = j
  · subst i
    by_contra nz
    apply noAxis j
    have normalize := C.smul_mem (Y j j)⁻¹ (columns j)
    convert normalize using 1
    funext r
    by_cases h : r = j
    · subst r
      simp [nz]
    · simp [h, off r j h]
  · exact off i j eq

/-- Local singleton controls give a unique extension for each satisfying
assignment, with arbitrarily many output equations and independent pads. -/
theorem block_fiber {A Z J : Type*} [Zero Z] (g : Z → Prop)
    (singleton : ∀ z, g z ↔ z = 0) (b : Z → K) (b0 : b 0 = 0)
    (f : A → J → K) (y : J → K) (x : A) (z : J → Z) :
    (∀ j, g (z j) ∧ f x j + b (z j) = y j) ↔ z = 0 ∧ f x = y := by
  constructor
  · intro h
    have hz : ∀ j, z j = 0 := fun j => (singleton _).mp (h j).1
    exact ⟨funext hz, funext fun j => by simpa [hz, b0] using (h j).2⟩
  · rintro ⟨rfl, h⟩ j
    simp [singleton, b0, h]

/-- Multiplication by hidden-coordinate literals suffices to obtain every
local consequence of jointly given controls. The ambient inputs and the map
to local coordinates can be arbitrary, including overlapping coordinate sets. -/
theorem hidden_local_consequences [Fintype I] {X A : Type*} (h : X → I → Bool)
    (C : Submodule K (X → K)) (controls : A → (I → Bool) → K)
    (given : ∀ a, (fun x => controls a (h x)) ∈ C)
    (split : ∀ (f : (I → Bool) → K), (fun x => f (h x)) ∈ C → ∀ i b,
      (fun x => if h x i = b then f (h x) else 0) ∈ C)
    (g : (I → Bool) → K)
    (valid : ∀ z, (∀ a, controls a z = 0) → g z = 0) :
    (fun x => g (h x)) ∈ C := by
  classical
  have isolate (z : I → Bool) (a : A) (s : Finset I) :
      (fun x => if ∀ i ∈ s, h x i = z i then controls a (h x) else 0) ∈ C := by
    induction s using Finset.induction_on with
    | empty => simpa using given a
    | @insert i s hi ih =>
      have part := split (fun w => if ∀ j ∈ s, w j = z j then controls a w else 0) ih i (z i)
      convert part using 1
      funext x
      by_cases e : h x i = z i <;> simp [e]
  have piece (z : I → Bool) : (fun x => if h x = z then g z else 0) ∈ C := by
    by_cases zero : g z = 0
    · simp only [zero, ite_self]
      exact C.zero_mem
    obtain ⟨a,ha⟩ : ∃ a, controls a z ≠ 0 := by
      by_contra! allZero
      exact zero (valid z allZero)
    have term := C.smul_mem (g z / controls a z) (isolate z a Finset.univ)
    convert term using 1
    funext x
    by_cases e : h x = z
    · simp [e,ha]
    · have diff : ¬ ∀ i, h x i = z i := fun allEq => e (funext allEq)
      simp [e,diff]
  convert C.sum_mem (t := Finset.univ) (fun z _ => piece z) using 1
  funext x
  simp [Finset.sum_apply]

/-! Finite certificate for the nine-input gadget. Packed output coefficients
use the first seven bits for controls and the eighth for the payload. -/
private def lin : Array Nat := #[95,213,76,22,119,78,241,108,85]
private def edges : Array Nat := #[231,109,70,174,59,95,47,197,32,247,101,47,184,43,68,116,
  51,201,165,228,66,87,171,73,127,179,100,161,60,218,162,58,64,253,251,223]

private def e (i j : Nat) : Nat := edges[8*i - i*(i-1)/2 + (j-i-1)]!
private def pairs (n : Nat) := (List.range n).flatMap fun j => (List.range j).map (·,j)
private def triples (n : Nat) := (List.range n).flatMap fun k => (pairs k).map fun (i,j) => (i,j,k)
private def quads (n : Nat) := (List.range n).flatMap fun l => (triples l).map fun (i,j,k) => (i,j,k,l)

def value (z : Nat) : Nat :=
  ((pairs 9).foldl (fun v (i,j) => if z.testBit i && z.testBit j then v ^^^ e i j else v)
    ((List.range 9).foldl (fun v i => if z.testBit i then v ^^^ lin[i]! else v) 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem nine_singleton : ((List.range 512).filter (fun z => (value z &&& 127) == 0)) = [0] := by
  decide

private def pack (l : List Bool) : Nat := l.foldr (fun b t => (t <<< 1) + b.toNat) 0
private def eliminate (rows : List Nat) : List Nat :=
  rows.foldl (fun piv v =>
    let r := piv.foldl (fun w p => min w (w ^^^ p)) v
    if r == 0 then piv else piv ++ [r]) []

private def cubicRows : List Nat := (triples 9).map fun (i,j,k) =>
  (e j k <<< (8*i)) ^^^ (e i k <<< (8*j)) ^^^ (e i j <<< (8*k))

private def productRow (a b : Nat) : Nat :=
  pack (((List.range 8).map fun i => a.testBit i && b.testBit i) ++
    (pairs 8).map fun (i,j) =>
      xor (a.testBit i && b.testBit j) (a.testBit j && b.testBit i))

private def pfRows : List Nat := (quads 9).map fun (i,j,k,l) =>
  productRow (e i j) (e k l) ^^^ productRow (e i k) (e j l) ^^^ productRow (e i l) (e j k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem nine_cubic_pivots : (eliminate cubicRows).length = 72 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem nine_pfaffian_pivots : (eliminate pfRows).length = 36 := by decide

end PfaffianSlice
