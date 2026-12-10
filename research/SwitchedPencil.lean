import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.ZMod.Basic

namespace SwitchedPencil

private lemma mul_sum_zero {R : Type*} [Ring R] (a : R) (xs : List R)
    (h : ∀ b ∈ xs, a*b=0) : a*xs.sum=0 := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    rw [List.sum_cons, mul_add, h b (by simp), ih (fun c hc => h c (by simp [hc])), add_zero]

/-- Ordered switch blocks factor even for noncommuting matrices. Only the
earlier-times-later products are required to vanish. -/
theorem ordered_factorization {R : Type*} [Ring R] (xs : List R)
    (h : xs.Pairwise (fun a b => a*b=0)) :
    (xs.map (fun x => 1+x)).prod = 1+xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨cross, tail⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih tail, add_mul, one_mul,
      mul_add, mul_one, mul_sum_zero a as cross, add_zero]
    ac_rfl

/-- For an arbitrary finite or infinite alphabet of linear updates, replacing
a prefix population by actual representatives spanning it preserves the next span. -/
theorem transport_span {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : I → V →ₗ[K] W) (s t : Set V)
    (same : Submodule.span K s = Submodule.span K t) :
    Submodule.span K (⋃ i, f i '' s) = Submodule.span K (⋃ i, f i '' t) := by
  simp only [Submodule.span_iUnion, ← Submodule.map_span, same]

/-- A nonzero final probe is witnessed by a retained actual prefix. -/
theorem probe_witness {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] K) (s t : Set V) (same : Submodule.span K s = Submodule.span K t)
    (hit : ∃ x ∈ s, f x ≠ 0) : ∃ x ∈ t, f x ≠ 0 := by
  by_contra! miss
  have bound : Submodule.span K t ≤ LinearMap.ker f := Submodule.span_le.mpr miss
  obtain ⟨x,hx,nonzero⟩ := hit
  exact nonzero (bound (same ▸ Submodule.subset_span hx))

open scoped Pointwise in
theorem concatenate_spans {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (s s' t t' : Set A) (left : Submodule.span K s = Submodule.span K s')
    (right : Submodule.span K t = Submodule.span K t') :
    Submodule.span K (s*t) = Submodule.span K (s'*t') := by
  rw [← Submodule.span_mul_span, ← Submodule.span_mul_span, left, right]

/-- Specializing a Boolean coordinate at its two signs cannot erase a
nonzero coefficient pair over the ternary field. -/
theorem ternary_restrictions (a b : ZMod 3) (lo : a+b=0) (hi : a-b=0) :
    a=0 ∧ b=0 := by
  revert lo hi
  revert a b
  decide

/-- Coordinate tuples for the ternary Walsh transform on binary controls. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def walsh : (n : Nat) → (Cube n → ZMod 3) → Cube n → ZMod 3
  | 0, a, _ => a ()
  | n+1, a, (b,y) =>
    let u := walsh n (fun m => a (false,m)) y
    let v := walsh n (fun m => a (true,m)) y
    if b then u-v else u+v

/-- After fixing the shared controls, a feasible private extension exists
exactly when at least one grouped Fourier coefficient survives. -/
theorem fibre_nonzero (n : Nat) (a : Cube n → ZMod 3) :
    (∃ y, walsh n a y ≠ 0) ↔ ∃ m, a m ≠ 0 := by
  induction n with
  | zero => exact ⟨fun ⟨_, h⟩ => ⟨(), h⟩, fun ⟨m, h⟩ => ⟨(), by cases m; exact h⟩⟩
  | succ n ih =>
    constructor
    · rintro ⟨⟨b, y⟩, hit⟩
      by_contra! h
      have hz (b : Bool) : walsh n (fun m => a (b,m)) y = 0 := by
        by_contra hn
        obtain ⟨m, hm⟩ := (ih _).mp ⟨y, hn⟩
        exact hm (h (b,m))
      cases b <;> simp [walsh, hz] at hit
    · rintro ⟨⟨b, m⟩, hit⟩
      obtain ⟨y, hy⟩ := (ih (fun s => a (b,s))).mpr ⟨m, hit⟩
      by_contra! vanish
      have hz := ternary_restrictions _ _ (vanish (false,y)) (vanish (true,y))
      cases b
      · exact hy hz.1
      · exact hy hz.2

end SwitchedPencil
