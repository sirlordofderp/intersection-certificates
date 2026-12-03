import QuadraticWitness
import Mathlib.Tactic.LinearCombination

/-! Algebraic core of the witness-preserving high-rank padding reduction. -/
namespace HighRankPadding
open Finset

/-- The binary norm from a nonsplit quadratic extension only vanishes at the origin. -/
theorem norm_test {K : Type*} [Field K] (e u v : K)
    (nonsplit : ∀ t : K, t^2 + t + e ≠ 0) :
    u^2 + u*v + e*v^2 = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    by_cases hv : v = 0
    · subst v
      simpa using h
    · exfalso
      apply nonsplit (u / v)
      field_simp [hv]
      linear_combination h
  · rintro ⟨rfl,rfl⟩
    simp

/-- Each original witness has exactly one extension; missing targets remain missing. -/
theorem padded_fiber {K X W : Type*} [Field K] [AddZeroClass W]
    (e : K) (f : X → W) (j : K → W) (j0 : j 0 = 0)
    (nonsplit : ∀ t : K, t^2+t+e ≠ 0) (x : X) (u v : K) (t : W) :
    (u^2 + u*v + e*v^2, f x + j (u^2*v)) = (0, t) ↔
      f x = t ∧ u = 0 ∧ v = 0 := by
  rw [Prod.mk.injEq, norm_test _ _ _ nonsplit]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,h⟩
    simpa [j0] using h
  · rintro ⟨h,rfl,rfl⟩
    simp [h,j0]

/-- Both field-valued coordinates are Boolean quadratic and have these cross terms. -/
theorem pad_polar {K : Type*} [Field K] [CharP K 2] (e u v x y : K) :
    ((u+x)^2 + (u+x)*(v+y) + e*(v+y)^2 - (u^2+u*v+e*v^2) - (x^2+x*y+e*y^2),
      (u+x)^2*(v+y) - u^2*v - x^2*y) = (u*y + x*v, u^2*y + x^2*v) := by
  rw [CharTwo.add_sq, CharTwo.add_sq]
  apply Prod.ext <;> dsimp <;> ring

/-- Any nonzero padding direction covers the entire norm output in its derivative. -/
theorem norm_direction_onto {K : Type*} [Field K] (u v : K) (h : u ≠ 0 ∨ v ≠ 0) :
    Function.Surjective (fun p : K × K => u*p.2 + p.1*v) := by
  intro c
  rcases h with hu | hv
  · refine ⟨(0,c/u), ?_⟩
    dsimp
    field_simp
    simp
  · refine ⟨(c/v,0), ?_⟩
    dsimp
    field_simp
    simp

/-- Orthogonality to every cross term gives two scalar equations. The hypotheses
are the square invariance and nondegeneracy of the binary absolute trace, and
surjectivity of the square map on the finite field. -/
theorem trace_radical {K E : Type*} [Field K] [AddCommGroup E]
    (tr : K →+ E) (sq : ∀ z, tr (z^2) = tr z)
    (detect : ∀ c, (∀ z, tr (c*z) = 0) → c = 0)
    (onto : Function.Surjective (fun z : K => z^2)) (a b u v : K) :
    (∀ x y : K, tr ((a*u+b*u^2)*y) + tr ((a*v)*x + (b*v)*x^2) = 0) ↔
      a*u+b*u^2 = 0 ∧ (a*v)^2+b*v = 0 := by
  have adj (x : K) : tr ((a*v)*x+(b*v)*x^2) = tr (((a*v)^2+b*v)*x^2) := by
    rw [add_mul, map_add, map_add, ← sq ((a*v)*x), mul_pow]
  simp_rw [adj]
  constructor
  · intro h
    constructor
    · apply detect
      intro y
      simpa using h 0 y
    · apply detect
      intro z
      obtain ⟨x,rfl⟩ := onto z
      simpa using h x 0
  · rintro ⟨h,k⟩ x y
    simp [h,k]

/-- A nonzero linearized binomial has at most one nonzero root. -/
theorem binomial_root {K : Type*} [Field K] {a b x : K} (coeff : a ≠ 0 ∨ b ≠ 0)
    (root : a*x+b*x^2 = 0) : x = 0 ∨ x = -a/b := by
  have h : x*(a+b*x) = 0 := by linear_combination root
  rcases mul_eq_zero.mp h with hx | hx
  · exact Or.inl hx
  · right
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hx
      tauto
    apply (eq_div_iff hb).mpr
    linear_combination hx

/-- The entire pad radical contains at most four points for any nonzero character. -/
theorem four_radical_points {K : Type*} [Field K] [DecidableEq K] (a b : K)
    (nonzero : a ≠ 0 ∨ b ≠ 0) (S : Finset (K × K))
    (roots : ∀ p ∈ S, a*p.1+b*p.1^2 = 0 ∧ (a*p.2)^2+b*p.2 = 0) :
    S.card ≤ 4 := by
  let U : Finset K := {0,-a/b}
  let V : Finset K := {0,-b/a^2}
  have coeff : b ≠ 0 ∨ a^2 ≠ 0 := nonzero.elim (fun h => Or.inr (pow_ne_zero _ h)) Or.inl
  have sub : S ⊆ U ×ˢ V := by
    intro p hp
    obtain ⟨u,v⟩ := roots p hp
    have vv : b*p.2+a^2*p.2^2=0 := by linear_combination v
    exact mem_product.mpr ⟨by simpa [U] using binomial_root nonzero u,
                           by simpa [V] using binomial_root coeff vv⟩
  have small (c : K) : ({0,c} : Finset K).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  calc S.card ≤ (U ×ˢ V).card := card_le_card sub
       _ = U.card * V.card := card_product _ _
       _ ≤ 2*2 := Nat.mul_le_mul (small _) (small _)

/-- For a genuine scalar trace combination of the two pad coordinates, every
finite set of radical vectors has size at most four. -/
theorem pad_polar_radical_bound {K E : Type*} [Field K] [DecidableEq K] [AddCommGroup E]
    (tr : K →+ E) (sq : ∀ z, tr (z^2) = tr z)
    (detect : ∀ c, (∀ z, tr (c*z) = 0) → c = 0)
    (onto : Function.Surjective (fun z : K => z^2))
    (a b : K) (nonzero : a ≠ 0 ∨ b ≠ 0) (S : Finset (K × K))
    (orth : ∀ p ∈ S, ∀ x y : K, tr (a*(p.1*y+x*p.2)+b*(p.1^2*y+x^2*p.2)) = 0) :
    S.card ≤ 4 := by
  apply four_radical_points a b nonzero S
  intro p hp
  apply (trace_radical tr sq detect onto a b p.1 p.2).mp
  intro x y
  rw [← map_add]
  convert orth p hp x y using 2
  ring

/-- A single trace-one element and invariance under squaring suffice for both
the exact prescribed fiber and the bound on every nonzero pad polar. -/
theorem norm_pencil_padding {K X W : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [AddZeroClass W] (tr : K →+ ZMod 2) (sq : ∀ z, tr (z^2) = tr z)
    (e : K) (trace_one : tr e ≠ 0) (f : X → W) (j : K → W) (j0 : j 0 = 0) :
    (∀ x u v t, (u^2+u*v+e*v^2, f x + j (u^2*v)) = (0,t) ↔
      f x = t ∧ u = 0 ∧ v = 0) ∧
    (∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → ∀ S : Finset (K × K),
      (∀ p ∈ S, ∀ x y : K, tr (a*(p.1*y+x*p.2)+b*(p.1^2*y+x^2*p.2)) = 0) →
      S.card ≤ 4) := by
  have nonsplit (z : K) (bad : z^2+z+e = 0) : False := by
    exact trace_one (by simpa [map_add, sq, CharTwo.add_self_eq_zero] using congrArg tr bad)
  have detect (c : K) (allZero : ∀ z, tr (c*z)=0) : c=0 := by
    by_contra hc
    have cancel : c*(e/c) = e := by field_simp
    exact trace_one (by simpa only [cancel] using allZero (e/c))
  have inj : Function.Injective (fun x : K => x^2) := by
    intro x y h
    simpa [sq_eq_sq_iff_eq_or_eq_neg, CharTwo.neg_eq] using h
  exact ⟨padded_fiber e f j j0 nonsplit,
    fun a b h S => pad_polar_radical_bound tr sq detect (Finite.surjective_of_injective inj) a b h S⟩

end HighRankPadding
