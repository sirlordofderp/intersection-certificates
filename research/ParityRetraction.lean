import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Abel

namespace ParityRetraction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A map fixing the retained points acts by one translation on any set whose
differences belong to their direction span. No affine chart is supplied. -/
theorem translation_on_discarded (R D : Set V) (f : V →ᵃ[K] V)
    (fixed : R.EqOn f (AffineMap.id K V)) (a : V)
    (parallel : ∀ x ∈ D, x - a ∈ vectorSpan K R) :
    ∃ d, ∀ x ∈ D, f x = x + d := by
  refine ⟨f a - a, ?_⟩
  intro x hx
  have eq := AffineMap.linear_eqOn_vectorSpan fixed (parallel x hx)
  change f.linear (x - a) = x - a at eq
  have h : f x - f a = x - a := by
    calc
      f x - f a = f.linear (x - a) := (f.linear_apply_vsub x a).symm
      _ = x - a := eq
  rw [← sub_eq_zero] at h ⊢
  convert h using 1; abel

/-- A packing obstruction to any model-pointwise affine retraction. -/
theorem no_affine_retraction (R D : Set V) (a : V)
    (parallel : ∀ x ∈ D, x - a ∈ vectorSpan K R)
    (obstruction : ∀ d : V, ∃ x ∈ D, x + d ∉ R) :
    ¬ ∃ f : V →ᵃ[K] V, R.EqOn f (AffineMap.id K V) ∧ Set.MapsTo f D R := by
  rintro ⟨f, fixed, maps⟩
  obtain ⟨d, translated⟩ := translation_on_discarded R D f fixed a parallel
  obtain ⟨x, hx, bad⟩ := obstruction d
  exact bad (translated x hx ▸ maps hx)

/-- A large local projection of discarded models cannot fit into the overlap
of two translated codebooks. The source and retained models may have different
logical labels. The axes, number of blocks, and tested parity are arbitrary. -/
theorem no_retraction_of_small_overlaps {I B : Type*} [AddCommGroup B] [DecidableEq B]
    (R D : Set V) (a : V) (ha : a ∈ D) (disjoint : a ∉ R)
    (parallel : ∀ x ∈ D, x - a ∈ vectorSpan K R) (proj : I → V →+ B)
    (active : ∀ d : V, d ≠ 0 → ∃ i, proj i d ≠ 0)
    (book seen : I → Finset B) (k : ℕ)
    (retained : ∀ x ∈ R, ∀ i, proj i x ∈ book i)
    (observed : ∀ i, seen i ⊆ book i)
    (realized : ∀ i, ∀ z ∈ seen i, ∃ x ∈ D, proj i x = z)
    (large : ∀ i, k < (seen i).card)
    (small : ∀ i, ∀ h : B, h ≠ 0 → ((book i).filter (fun z => z+h ∈ book i)).card ≤ k) :
    ¬ ∃ f : V →ᵃ[K] V, R.EqOn f (AffineMap.id K V) ∧ Set.MapsTo f D R := by
  apply no_affine_retraction R D a parallel
  intro d
  by_cases zero : d = 0
  · exact ⟨a, ha, by simpa [zero] using disjoint⟩
  obtain ⟨i, hi⟩ := active d zero
  by_contra! fits
  have sub : seen i ⊆ (book i).filter (fun z => z + proj i d ∈ book i) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := realized i z hz
    exact Finset.mem_filter.mpr ⟨observed i hz, by simpa using retained _ (fits x hx) i⟩
  exact (Nat.not_le_of_lt (large i)) ((Finset.card_le_card sub).trans (small i _ hi))

/-- Exchange a virtual direction for a genuine local difference outside
the span of the other selected blocks. -/
theorem realized_exchange (D : Set V) (W : Submodule K V) {u : V}
    (covered : u ∈ Submodule.span K D) (essential : u ∉ W) :
    ∃ d ∈ D, d ∉ W := by
  by_contra! fail
  exact essential ((Submodule.span_le.mpr fail) covered)

private def mul32 (x y : Nat) : Nat :=
  ((List.range 5).foldl (fun (state : Nat × Nat) i =>
    let a := state.1
    ((a <<< 1) ^^^ (if a.testBit 4 then 37 else 0),
     state.2 ^^^ (if y.testBit i then a else 0))) (x, 0)).2

private def book (one : Bool) := (List.range 32).map (fun x =>
  let c := mul32 x (mul32 x x)
  x + 32 * (if one then mul32 2 c ^^^ x ^^^ 4 else c))

private def masks : List Nat := [1,2,16,128,256,512,5,9,33,513,6,34,66,130,514,
  12,36,260,516,72,264,48,272,160,288,192,384]
private def decode (w : Nat) := (masks.filter (fun m => w &&& m == m)).length % 2

set_option maxRecDepth 10000 in
theorem quadratic_symbol_table :
    masks.all (fun m => ((List.range 10).filter m.testBit).length ≤ 2 && m < 1024) = true ∧
    (book false).all (fun w => decode w == 0) = true ∧
    (book true).all (fun w => decode w == 1) = true := by decide

private def triples : List (Nat × Nat × Nat) := [(43,533,180),(46,258,225),(51,483,936),
  (52,742,128),(63,840,706),(68,593,1010),(69,635,25),(131,593,792),(259,997,25),(515,444,525)]
private def independentRows (rows : List Nat) := rows.foldl (fun (p : List Nat) r =>
  let s := p.foldl (fun v w => min v (v ^^^ w)) r
  if s == 0 then p else p ++ [s]) []

set_option maxRecDepth 10000 in
theorem common_directions_table :
    triples.all (fun (d,u,v) => (book false).contains u && (book false).contains (u ^^^ d) &&
      (book true).contains v && (book true).contains (v ^^^ d)) = true ∧
    (independentRows (triples.map Prod.fst)).length = 10 := by decide

end ParityRetraction
