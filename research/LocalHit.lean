import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- The argument applies even when the local functions cancel. -/
namespace LocalHit
open Finset

variable {ι J K : Type*} [DecidableEq ι] [Field K]

def delta (g : Finset ι → K) (X : Finset ι) : K :=
  ∑ T ∈ X.powerset, (-1 : K) ^ T.card * g T

theorem missing (g : Finset ι → K) (X : Finset ι) (a : ι) (ha : a ∈ X)
    (blind : ∀ T, g (insert a T) = g T) : delta g X = 0 := by
  have h : a ∉ X.erase a := notMem_erase _ _
  unfold delta
  conv_lhs => arg 1; rw [← insert_erase ha]
  rw [sum_powerset_insert h, ← sum_add_distrib]
  apply sum_eq_zero
  intro T hT
  have h' := notMem_mono (mem_powerset.mp hT) h
  rw [blind, card_insert_of_notMem h', pow_succ]
  simp

/-- Every inclusion-minimal nonzero point of a sum lies inside the scope of
one summand. A point is encoded by the coordinates changed from a fixed origin. -/
theorem minimal (I : Finset J) (S : J → Finset ι) (g : J → Finset ι → K)
    (blind : ∀ j ∈ I, ∀ a ∉ S j, ∀ T, g j (insert a T) = g j T)
    (X : Finset ι) (hit : ∑ j ∈ I, g j X ≠ 0)
    (smaller : ∀ T ⊂ X, ∑ j ∈ I, g j T = 0) :
    ∃ j ∈ I, X ⊆ S j := by
  classical
  by_contra no
  have z : delta (fun T => ∑ j ∈ I, g j T) X = 0 := by
    unfold delta
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    have h : ¬ X ⊆ S j := fun s => no ⟨j, hj, s⟩
    obtain ⟨a,ha,hs⟩ := not_subset.mp h
    exact missing (g j) X a ha (blind j hj a hs)
  unfold delta at z
  rw [sum_eq_single_of_mem X (mem_powerset.mpr (Subset.refl X))] at z
  · exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hit) z
  · intro T hT ne
    dsimp only
    rw [smaller T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hT, ne⟩), mul_zero]

theorem extract (I : Finset J) (S : J → Finset ι) (g : J → Finset ι → K)
    (blind : ∀ j ∈ I, ∀ a ∉ S j, ∀ T, g j (insert a T) = g j T)
    (X : Finset ι) (hit : ∑ j ∈ I, g j X ≠ 0) :
    ∃ T ⊆ X, (∑ j ∈ I, g j T ≠ 0) ∧ ∃ j ∈ I, T ⊆ S j := by
  classical
  let F := X.powerset.filter (fun T => ∑ j ∈ I, g j T ≠ 0)
  have h : X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl X), hit⟩
  obtain ⟨T, ht, least⟩ := exists_min_image F Finset.card ⟨X, h⟩
  obtain ⟨hs, hv⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  refine ⟨T, sub, hv, minimal I S g blind T hv ?_⟩
  intro U hU
  by_contra nz
  have hu : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hU.1 sub), nz⟩
  exact (not_lt.mpr (least U hu)) (card_lt_card hU)

section Prices

variable (p : ι → ℕ)

def price (S : Finset ι) := ∏ i ∈ S, (p i - 1)

def candidates (U : Finset ι) (r : ℕ) :=
  U.powerset.filter (fun S => price p S ≤ r^2)

theorem divides_code (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (i : ι) (S : Finset ι) : p i ∣ ∏ a ∈ S, p a ↔ i ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [(hp i).not_dvd_one]
  | @insert a S ha ih =>
    rw [prod_insert ha, (hp i).dvd_mul, (hp a).dvd_iff_eq (hp i).ne_one,
        inj.eq_iff, ih, mem_insert, eq_comm (a := a)]

/-- Encode a set by its positive product of distinct primes. -/
theorem fourth_power (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (odd : ∀ i, 3 ≤ p i) (U : Finset ι) (r : ℕ) :
    (candidates p U r).card ≤ r^4 := by
  let code := fun S : Finset ι => ∏ i ∈ S, p i
  have unique : Function.Injective code := by
    intro A B e
    ext i
    rw [← divides_code p hp inj i A, ← divides_code p hp inj i B]
    exact Iff.of_eq (congrArg (fun t => p i ∣ t) e)
  have bound : ∀ S ∈ candidates p U r, code S ≤ r^4 := by
    intro S hS
    calc
      code S ≤ ∏ i ∈ S, (p i - 1)^2 := by
        apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro i _
        have h := odd i
        have e := Nat.mul_le_mul_left (p i - 1) (show 2 ≤ p i - 1 by omega)
        rw [sq]
        omega
      _ = (price p S)^2 := by rw [price, prod_pow]
      _ ≤ (r^2)^2 := Nat.pow_le_pow_left (mem_filter.mp hS).2 _
      _ = r^4 := by rw [← pow_mul]
  have sub : (candidates p U r).image (fun S => code S - 1) ⊆ range (r^4) := by
    intro a ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    have pos : 0 < code S := prod_pos (fun i _ => (hp i).pos)
    have e := bound S hs
    exact mem_range.mpr (by omega)
  have hi : Function.Injective (fun S => code S - 1) := by
    intro A B e
    have pa : 0 < code A := prod_pos (fun i _ => (hp i).pos)
    have pb : 0 < code B := prod_pos (fun i _ => (hp i).pos)
    apply unique
    dsimp only at e
    omega
  simpa only [card_image_of_injective _ hi, card_range] using card_le_card sub

/-- The spectral argument in the note supplies the local functions and their
scope bounds. The finite search itself needs only p, U, r and the verifier. -/
theorem weighted_recovery (hp : ∀ i, (p i).Prime) (inj : Function.Injective p)
    (odd : ∀ i, 3 ≤ p i) (U : Finset ι) (r : ℕ)
    (I : Finset J) (S : J → Finset ι) (g : J → Finset ι → K)
    (blind : ∀ j ∈ I, ∀ a ∉ S j, ∀ T, g j (insert a T) = g j T)
    (cost : ∀ j ∈ I, price p (S j) ≤ r^2)
    (valid : Finset ι → Prop)
    (sound : ∀ T ⊆ U, (∑ j ∈ I, g j T) ≠ 0 → valid T)
    (X : Finset ι) (within : X ⊆ U) (hit : ∑ j ∈ I, g j X ≠ 0) :
    (candidates p U r).card ≤ r^4 ∧ ∃ T ∈ candidates p U r, valid T := by
  obtain ⟨T,sub,nz,j,hj,ts⟩ := extract I S g blind X hit
  have tu := Subset.trans sub within
  refine ⟨fourth_power p hp inj odd U r, T, mem_filter.mpr ⟨mem_powerset.mpr tu, ?_⟩,
    sound T tu nz⟩
  apply le_trans _ (cost j hj)
  exact prod_le_prod_of_subset_of_one_le₀ ts (fun _ _ => Nat.zero_le _)
    (fun i _ _ => by have := odd i; omega)

end Prices
end LocalHit
