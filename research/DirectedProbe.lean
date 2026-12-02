import AffineShortfall
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! A prescribed odd probe for an arbitrary binary directed matrix is equivalent to
creation of an invertible principal minor by adding the probe to one row. -/
namespace DirectedProbe

open Matrix Finset
open scoped BigOperators
open AffineShortfall (Bit bit_eq_zero_or_one)

variable {V : Type*} [Fintype V] [DecidableEq V]

def Model (N : Matrix V V Bit) (x : V → Bit) : Prop :=
  ∀ i, x i ≠ 0 → (N *ᵥ x) i = 0

def support (x : V → Bit) : Finset V := Finset.univ.filter (fun i => x i ≠ 0)

omit [DecidableEq V] in
@[simp] theorem mem_support (x : V → Bit) (i : V) : i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

def pad (s : Finset V) (y : s → Bit) (i : V) : Bit :=
  if h : i ∈ s then y ⟨i, h⟩ else 0

omit [Fintype V] in
@[simp] theorem pad_inside {s : Finset V} (y : s → Bit) (i : s) : pad s y i = y i := by
  simp [pad, i.property]

def principal (N : Matrix V V Bit) (s : Finset V) : Matrix s s Bit :=
  N.submatrix Subtype.val Subtype.val

theorem dot_pad (a : V → Bit) (s : Finset V) (y : s → Bit) :
    a ⬝ᵥ pad s y = (fun j : s => a j) ⬝ᵥ y := by
  classical
  unfold dotProduct
  calc
    _ = ∑ i ∈ s, a i * pad s y i := by
      exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [pad, hi])).symm
    _ = _ := by
      rw [← Finset.sum_attach s]
      simp

theorem restrict_mul_pad (N : Matrix V V Bit) (s : Finset V) (y : s → Bit) (i : s) :
    (N *ᵥ pad s y) i = (principal N s *ᵥ y) i := dot_pad (N i) s y

theorem pad_model {N : Matrix V V Bit} {s : Finset V} {y : s → Bit}
    (hy : principal N s *ᵥ y = 0) : Model N (pad s y) := by
  intro i hi
  by_cases h : i ∈ s
  · exact (restrict_mul_pad N s y ⟨i,h⟩).trans (congrFun hy ⟨i,h⟩)
  · exact False.elim (hi (by simp [pad,h]))

/-- A row update admits an invertible result precisely in the corank-one
case where the probe separates every nonzero vector of the old kernel. -/
theorem update_detects_kernel (A : Matrix V V Bit) (a : V → Bit) (hs : A.det = 0) :
    (∃ i, (A.updateRow i (A i + a)).det ≠ 0) ↔
      ∀ y, A *ᵥ y = 0 → a ⬝ᵥ y = 0 → y = 0 := by
  classical
  constructor
  · rintro ⟨i, hi⟩ y hy ha
    apply Matrix.eq_zero_of_mulVec_eq_zero hi
    have hiy : A i ⬝ᵥ y = 0 := congrFun hy i
    rw [Matrix.updateRow_mulVec, add_dotProduct, hiy, ha, hy]
    simp
  · intro hk
    obtain ⟨z, hzn, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hs
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by simpa [funext_iff] using hzn
    refine ⟨i, fun hd => ?_⟩
    obtain ⟨y, hyn, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    rw [Matrix.updateRow_mulVec, add_dotProduct] at hy
    have hsingle : A *ᵥ y = Pi.single i (a ⬝ᵥ y) := by
      funext j
      by_cases hj : j = i
      · subst j
        have he : A i ⬝ᵥ y + a ⬝ᵥ y = 0 := by simpa using congrFun hy i
        rw [Pi.single_eq_same]
        change A i ⬝ᵥ y = a ⬝ᵥ y
        calc _ = (A i ⬝ᵥ y + a ⬝ᵥ y) + a ⬝ᵥ y := by simp [add_assoc, CharTwo.add_self_eq_zero]
             _ = _ := by simp [he]
      · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using congrFun hy j
    have hzero : z ⬝ᵥ (A *ᵥ y) = 0 := by rw [Matrix.dotProduct_mulVec, hz, zero_dotProduct]
    rw [hsingle, dotProduct_single] at hzero
    have ha := (mul_eq_zero.mp hzero).resolve_left hi
    exact hyn (hk y (by simpa [ha] using hsingle) ha)

private theorem min_model {N : Matrix V V Bit} {a : V → Bit}
    (h : ∃ x, Model N x ∧ a ⬝ᵥ x = 1) :
    ∃ x, Model N x ∧ a ⬝ᵥ x = 1 ∧
      ∀ y, Model N y → a ⬝ᵥ y = 1 → (support x).card ≤ (support y).card := by
  classical
  let P (n : ℕ) := ∃ x, Model N x ∧ a ⬝ᵥ x = 1 ∧ (support x).card = n
  have ex : ∃ n, P n := by obtain ⟨x, hx, ha⟩ := h; exact ⟨_, x, hx, ha, rfl⟩
  obtain ⟨x, hx, ha, hc⟩ := Nat.find_spec ex
  exact ⟨x, hx, ha, fun y hy hy' => hc ▸ Nat.find_min' ex ⟨y, hy, hy', rfl⟩⟩

/-- Minimal odd support forces the probe to separate the entire kernel of
the principal matrix on that support. -/
theorem minimal_support_kernel (N : Matrix V V Bit) (a x : V → Bit)
    (hx : Model N x) (ha : a ⬝ᵥ x = 1)
    (hmin : ∀ y, Model N y → a ⬝ᵥ y = 1 → (support x).card ≤ (support y).card) :
    ∀ z : support x → Bit, principal N (support x) *ᵥ z = 0 →
      (fun j : support x => a j) ⬝ᵥ z = 0 → z = 0 := by
  classical
  let s := support x
  intro z hz hza
  by_contra hzn
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by simpa [funext_iff] using hzn
  let y := x + pad s z
  have hsub : support y ⊆ s := by
    intro j hj
    by_contra hn
    have hxj : x j = 0 := by simpa [s] using hn
    exact (mem_support y j).mp hj (by simp [y, pad, hn, hxj])
  have hsmall : support y ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    have hyi : i.val ∈ support y := he ▸ i.property
    have oneX := (bit_eq_zero_or_one (x i)).resolve_left ((mem_support x i).mp i.property)
    have oneZ := (bit_eq_zero_or_one (z i)).resolve_left hi
    exact (mem_support y i).mp hyi (by simp [y, s, oneX, oneZ, CharTwo.add_self_eq_zero])
  have hym : Model N y := by
    intro j hj
    have hjs := hsub ((mem_support y j).mpr hj)
    have hrow := (restrict_mul_pad N s z ⟨j,hjs⟩).trans (congrFun hz ⟨j,hjs⟩)
    change (N *ᵥ (x + pad s z)) j = _
    rw [Matrix.mulVec_add, Pi.add_apply, hx j ((mem_support x j).mp hjs), zero_add]
    exact hrow
  have hya : a ⬝ᵥ y = 1 := by simpa [y, dotProduct_add, dot_pad, hza, s] using ha
  exact (Nat.not_lt_of_ge (hmin y hym hya)) (Finset.card_lt_card hsmall)

omit [Fintype V] in
private theorem principal_update_inside (N : Matrix V V Bit) (a : V → Bit) (s : Finset V) (i : s) :
    principal (N.updateRow i (N i + a)) s =
      (principal N s).updateRow i (principal N s i + fun j : s => a j) := by
  ext j k
  by_cases hj : j = i
  · subst j
    simp [principal, Matrix.updateRow, Function.update]
  · have hji : (j : V) ≠ i := fun eq => hj (Subtype.ext eq)
    simp [principal, Matrix.updateRow, Function.update, hj, hji]

omit [Fintype V] in
private theorem principal_update_outside (N : Matrix V V Bit) (a : V → Bit) (s : Finset V)
    (i : V) (hi : i ∉ s) : principal (N.updateRow i (N i + a)) s = principal N s := by
  ext j k
  have hji : (j : V) ≠ i := fun h => hi (h ▸ j.property)
  simp [principal, Matrix.updateRow, Function.update, hji]

/-- Directed principal-minor criterion: an attainable odd probe is equivalent to
a newly invertible principal submatrix after adding the probe to one row. -/
theorem odd_iff_created_minor (N : Matrix V V Bit) (a : V → Bit) :
    (∃ x, Model N x ∧ a ⬝ᵥ x = 1) ↔
    ∃ i : V, ∃ s : Finset V, (principal N s).det = 0 ∧
      (principal (N.updateRow i (N i + a)) s).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨x,hx,ha,hmin⟩ := min_model h
    let s := support x
    let y : s → Bit := fun j => x j
    have eq : pad s y = x := by
      funext j
      by_cases hj : j ∈ s
      · simp [pad, y, hj]
      · have hzero : x j = 0 := by simpa [s] using hj
        simp [pad, hj, hzero]
    have hy : principal N s *ᵥ y = 0 := by
      funext j
      rw [← restrict_mul_pad, eq]
      exact hx j ((mem_support x j).mp j.property)
    have hodd : (fun j : s => a j) ⬝ᵥ y = 1 := by rw [← dot_pad, eq, ha]
    have hyn : y ≠ 0 := fun he => by simp [he] at hodd
    have hs := Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hyn, hy⟩
    obtain ⟨i, hi⟩ := (update_detects_kernel (principal N s) (fun j : s => a j) hs).mpr
      (minimal_support_kernel N a x hx ha hmin)
    exact ⟨i, s, hs, by rwa [principal_update_inside]⟩
  · rintro ⟨i, s, hs, hi⟩
    by_cases his : i ∈ s
    · let j : s := ⟨i, his⟩
      have hupdate := principal_update_inside N a s j
      rw [hupdate] at hi
      obtain ⟨y, hyn, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
      have hk := (update_detects_kernel (principal N s) (fun t : s => a t) hs).mp ⟨j, hi⟩
      refine ⟨pad s y, pad_model hy, ?_⟩
      rw [dot_pad]
      exact (bit_eq_zero_or_one _).resolve_left (fun hz => hyn (hk y hy hz))
    · exact False.elim (hi ((congrArg Matrix.det (principal_update_outside N a s i his)).trans hs))

def MinorSupport (N : Matrix V V Bit) : Set (Finset V) :=
  {s | (principal N s).det ≠ 0}

/-- The invariant formulation includes proper containment. -/
theorem invariant_iff_containment (N : Matrix V V Bit) (a : V → Bit) :
    (∀ x, Model N x → a ⬝ᵥ x = 0) ↔
    ∀ i, MinorSupport (N.updateRow i (N i + a)) ⊆ MinorSupport N := by
  classical
  constructor
  · intro h i s hu
    change (principal N s).det ≠ 0
    intro hs
    obtain ⟨x, hx, ha⟩ := (odd_iff_created_minor N a).mpr ⟨i, s, hs, hu⟩
    exact zero_ne_one ((h x hx).symm.trans ha)
  · intro h x hx
    apply (bit_eq_zero_or_one _).resolve_right
    intro ha
    obtain ⟨i,s,hs,hu⟩ := (odd_iff_created_minor N a).mp ⟨x,hx,ha⟩
    exact (h i hu) hs

/-- An active coordinate may choose any row in its own family. Inactive
coordinates can take an arbitrary option, including the normalized baseline. -/
def ChoiceModel (R : V → Set (V → Bit)) (x : V → Bit) : Prop :=
  ∀ i, x i ≠ 0 → ∃ v ∈ R i, v ⬝ᵥ x = 0

theorem choice_odd_iff_created_minor (R : V → Set (V → Bit)) (hR : ∀ i, (R i).Nonempty)
    (a : V → Bit) :
    (∃ x, ChoiceModel R x ∧ a ⬝ᵥ x = 1) ↔
    ∃ N : Matrix V V Bit, (∀ i, N i ∈ R i) ∧ ∃ i : V, ∃ s : Finset V,
      (principal N s).det = 0 ∧ (principal (N.updateRow i (N i + a)) s).det ≠ 0 := by
  classical
  constructor
  · rintro ⟨x,hx,ha⟩
    have rows (i : V) : ∃ v ∈ R i, x i ≠ 0 → v ⬝ᵥ x = 0 := by
      by_cases hi : x i ≠ 0
      · obtain ⟨v,hv,he⟩ := hx i hi
        exact ⟨v,hv,fun _ => he⟩
      · obtain ⟨v,hv⟩ := hR i
        exact ⟨v,hv,fun hn => False.elim (hi hn)⟩
    choose N hn he using rows
    exact ⟨N, hn, (odd_iff_created_minor N a).mp ⟨x,he,ha⟩⟩
  · rintro ⟨N,hN,h⟩
    obtain ⟨x,hx,ha⟩ := (odd_iff_created_minor N a).mpr h
    exact ⟨x,fun i hi => ⟨N i,hN i,hx i hi⟩,ha⟩

section Tags

open MvPolynomial
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The exponent vector has a different variable for every row and option. -/
noncomputable def tag (c : V → J) : (V × J) →₀ ℕ := ∑ i, Finsupp.single (i, c i) 1

omit [Fintype J] in
theorem tag_apply (c : V → J) (i : V) (j : J) :
    tag c (i,j) = if c i = j then 1 else 0 := by
  classical
  unfold tag
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro k _ hk
    simp [hk]
  · simp

omit [Fintype J] in
theorem tag_injective : Function.Injective (tag (V := V) (J := J)) := by
  intro c d he
  funext i
  have val := congrArg (fun e : (V × J) →₀ ℕ => e (i, c i)) he
  simp only [tag_apply, ite_true] at val
  by_contra h
  simp [Ne.symm h] at val

/-- A row may choose a vector with its own variable as scalar coefficient. -/
noncomputable def tagged (R : V → J → V → Bit) : Matrix V V (MvPolynomial (V × J) Bit) :=
  fun i => ∑ j : J, (X (i,j) : MvPolynomial (V × J) Bit) • (fun t => C (R i j t))

omit [DecidableEq J] in
/-- Full polynomial expansion. The surviving monomials select one option in
each row, and their coefficients are the corresponding binary determinants. -/
theorem tagged_det (R : V → J → V → Bit) :
    (tagged R).det = ∑ c : V → J, monomial (tag c) (Matrix.det fun i => R i (c i)) := by
  classical
  let P := MvPolynomial (V × J) Bit
  let row (i : V) (j : J) : V → P := fun t => C (R i j t)
  let f := (Matrix.detRowAlternating : (V → P) [⋀^V]→ₗ[P] P).toMultilinearMap
  change f (fun i => ∑ j : J, (X (i,j) : P) • row i j) = _
  rw [f.map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [f.map_smul_univ]
  change (∏ i, X (i, c i)) * (Matrix.det fun i => row i (c i)) = _
  have hmap : (Matrix.det fun i => row i (c i)) =
      (C : Bit →+* P) (Matrix.det fun i => R i (c i)) :=
    (RingHom.map_det (C : Bit →+* P) (fun i => R i (c i))).symm
  rw [hmap, mul_comm]
  exact (monomial_sum_index _ _ _).symm

theorem tagged_coeff (R : V → J → V → Bit) (c : V → J) :
    (tagged R).det.coeff (tag c) = Matrix.det fun i => R i (c i) := by
  classical
  rw [tagged_det, coeff_sum]
  simp [coeff_monomial, tag_injective.eq_iff]

private theorem support_is_tag (R : V → J → V → Bit) {e : (V × J) →₀ ℕ}
    (h : e ∈ (tagged R).det.support) : ∃ c : V → J, tag c = e := by
  classical
  by_contra! hn
  apply (MvPolynomial.mem_support_iff.mp h)
  rw [tagged_det, coeff_sum]
  exact Finset.sum_eq_zero fun c _ => by simp [coeff_monomial, hn c]

/-- A fresh tag in each row selects its identity row and omits that index
from the principal minor. All other tags retain their option occurrence. -/
def withIdle (R : V → J → V → Bit) (i : V) : Option J → V → Bit
  | none => (1 : Matrix V V Bit) i
  | some j => R i j

def activeChoice (s : Finset V) (c : V → J) (i : V) : Option J :=
  if i ∈ s then some (c i) else none

theorem principal_coeff (R : V → J → V → Bit) (s : Finset V) (c : V → J) :
    (tagged (withIdle R)).det.coeff (tag (activeChoice s c)) =
      (principal (fun i => R i (c i)) s).det := by
  rw [tagged_coeff]
  refine (congrArg Matrix.det ?_).trans
    (Matrix.det_piecewise_one_eq_submatrix_det (Matrix.of fun i => R i (c i)) s)
  ext i j
  by_cases hi : i ∈ s <;> simp [activeChoice, withIdle, hi, Matrix.of_apply]

omit [Fintype J] [DecidableEq J] in
private theorem split_choice [Nonempty J] (c : V → Option J) :
    ∃ s : Finset V, ∃ f : V → J, c = activeChoice s f := by
  classical
  let j₀ : J := Classical.choice ‹Nonempty J›
  refine ⟨Finset.univ.filter (fun i => (c i).isSome), fun i => (c i).getD j₀, ?_⟩
  funext i
  cases e : c i <;> simp [activeChoice, e]

/-- Symbolic containment compares exactly matching labelled principal minors,
without any enumeration in the definition of the two determinant matrices. -/
theorem tagged_containment_iff [Nonempty J] (T R : V → J → V → Bit) :
    (tagged (withIdle T)).det.support ⊆ (tagged (withIdle R)).det.support ↔
      ∀ c : V → J, MinorSupport (fun i => T i (c i)) ⊆ MinorSupport (fun i => R i (c i)) := by
  classical
  constructor
  · intro h c s hs
    have ht : tag (activeChoice s c) ∈ (tagged (withIdle T)).det.support :=
      MvPolynomial.mem_support_iff.mpr (by rwa [principal_coeff])
    have hr := MvPolynomial.mem_support_iff.mp (h ht)
    rwa [principal_coeff] at hr
  · intro h e he
    obtain ⟨d,rfl⟩ := support_is_tag (withIdle T) he
    obtain ⟨s,c,rfl⟩ := split_choice d
    have ht := MvPolynomial.mem_support_iff.mp he
    rw [principal_coeff] at ht
    apply MvPolynomial.mem_support_iff.mpr
    rw [principal_coeff]
    exact h c ht

def bumpRows (R : V → J → V → Bit) (a : V → Bit) (i t : V) (j : J) : V → Bit :=
  if t = i then R t j + a else R t j

/-- The full arbitrary-width reduction. For each row the updated determinant
changes its active options only. Identity tags for inactive rows stay fixed. -/
theorem choice_invariant_iff_tagged_containment [Nonempty J]
    (R : V → J → V → Bit) (a : V → Bit) :
    (∀ x, ChoiceModel (fun i => Set.range (R i)) x → a ⬝ᵥ x = 0) ↔
    ∀ i, (tagged (withIdle (bumpRows R a i))).det.support ⊆ (tagged (withIdle R)).det.support := by
  classical
  have update (i : V) (c : V → J) : (fun t => bumpRows R a i t (c t)) =
      (Matrix.updateRow (fun t => R t (c t)) i (R i (c i) + a)) := by
    funext t k
    by_cases h : t = i <;> simp [bumpRows, Matrix.updateRow, Matrix.of_apply, Function.update, h]
  simp only [tagged_containment_iff, update]
  constructor
  · intro h i c
    apply (invariant_iff_containment (fun t => R t (c t)) a).mp _ i
    intro x hx
    exact h x (fun j hj => ⟨R j (c j), ⟨c j, rfl⟩, hx j hj⟩)
  · intro h x hx
    by_contra hn
    have ha := (bit_eq_zero_or_one _).resolve_left hn
    obtain ⟨N,hN,i,s,hs,hu⟩ := (choice_odd_iff_created_minor
      (fun t => Set.range (R t)) (fun _ => Set.range_nonempty _) a).mp ⟨x,hx,ha⟩
    choose c hc using hN
    have eq : (fun t => R t (c t)) = N := funext hc
    have hh := h i c
    change MinorSupport ((show Matrix V V Bit from fun t => R t (c t)).updateRow i
      ((show Matrix V V Bit from fun t => R t (c t)) i + a)) ⊆ MinorSupport (fun t => R t (c t)) at hh
    rw [eq] at hh
    exact (hh hu) hs

end Tags

end DirectedProbe
