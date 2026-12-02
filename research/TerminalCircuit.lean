import DirectedProbe

/-! The matrix whose three column blocks are [N, I, 0; aᵀ, 0, 1] represents
the prescribed-probe problem as the existence of a support-minimal binary
column dependence through a specified terminal. At most one column of each
paired color may appear. -/
namespace TerminalCircuit

open Matrix AffineShortfall
open DirectedProbe (support mem_support)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Column (V : Type*) := Option (V ⊕ V)

/-- The two columns indexed by the same vertex have the same color.
The terminal column is the index `none`. -/
def colorful (w : Column V → Bit) : Prop :=
  ∀ i, w (some (.inl i)) ≠ 0 → w (some (.inr i)) = 0

def matrix (N : Matrix V V Bit) (a : V → Bit) :
    Matrix (Option V) (Column V) Bit
  | some i, some (.inl j) => N i j
  | some i, some (.inr j) => (1 : Matrix V V Bit) i j
  | none, some (.inl j) => a j
  | none, none => 1
  | _, _ => 0

/-- On a binary field a circuit is the support of a nonzero null vector
whose support contains no smaller nonzero null vector. -/
def IsCircuit {I K : Type*} [Fintype K] (M : Matrix I K Bit) (w : K → Bit) : Prop :=
  w ≠ 0 ∧ M *ᵥ w = 0 ∧
    ∀ z : K → Bit, z ≠ 0 → M *ᵥ z = 0 → ¬ support z ⊂ support w

/-- Each labeled column with a nonzero coefficient in a binary dependence
is retained in a circuit contained in that dependence. -/
theorem exists_circuit_through {I K : Type*} [Fintype K] (M : Matrix I K Bit)
    (t : K) (w : K → Bit) (hw : M *ᵥ w = 0) (ht : w t ≠ 0) :
    ∃ u, IsCircuit M u ∧ u t ≠ 0 ∧ support u ⊆ support w := by
  classical
  let Good (u : K → Bit) := M *ᵥ u = 0 ∧ u t ≠ 0 ∧ support u ⊆ support w
  let P (n : ℕ) := ∃ u, Good u ∧ (support u).card = n
  have ex : ∃ n, P n := ⟨_, w, ⟨hw,ht,Finset.Subset.rfl⟩, rfl⟩
  obtain ⟨u, ⟨hu,hut,hus⟩, hc⟩ := Nat.find_spec ex
  have hmin (v : K → Bit) (hv : Good v) : (support u).card ≤ (support v).card :=
    hc ▸ Nat.find_min' ex ⟨v,hv,rfl⟩
  refine ⟨u, ⟨fun e => hut (congrFun e t), hu, ?_⟩, hut, hus⟩
  intro z hzn hz hsmall
  have hzu := (Finset.ssubset_iff_subset_ne.mp hsmall).1
  by_cases hzt : z t ≠ 0
  · exact (Nat.not_lt_of_ge (hmin z ⟨hz, hzt, hzu.trans hus⟩)) (Finset.card_lt_card hsmall)
  · have zeroT := not_ne_iff.mp hzt
    have sub : support (u+z) ⊆ support u := by
      intro i hi
      by_contra hn
      have ui : u i = 0 := by simpa using hn
      have zi : z i = 0 := by simpa using mt (@hzu i) hn
      exact (mem_support _ _).mp hi (by simp [ui, zi])
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by simpa [funext_iff] using hzn
    have hui : i ∈ support u := hzu ((mem_support _ _).mpr hi)
    have oneU := (bit_eq_zero_or_one _).resolve_left ((mem_support _ _).mp hui)
    have oneZ := (bit_eq_zero_or_one _).resolve_left hi
    have strict : support (u+z) ⊂ support u := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => ?_⟩
      have inSum := he.symm ▸ hui
      exact (mem_support (u+z) i).mp inSum (by simp [oneU, oneZ, CharTwo.add_self_eq_zero])
    apply (Nat.not_lt_of_ge (hmin (u+z) ?_)) (Finset.card_lt_card strict)
    exact ⟨by rw [Matrix.mulVec_add, hu, hz, add_zero],
      by simpa [zeroT] using hut, sub.trans hus⟩

theorem top (N : Matrix V V Bit) (a : V → Bit) (w : Column V → Bit) (i : V) :
    (matrix N a *ᵥ w) (some i) =
      (N *ᵥ (fun j => w (some (.inl j)))) i + w (some (.inr i)) := by
  simp [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sum_type, matrix, Matrix.one_apply,
    ite_mul, Finset.sum_ite_eq]

theorem bottom (N : Matrix V V Bit) (a : V → Bit) (w : Column V → Bit) :
    (matrix N a *ᵥ w) none = w none + a ⬝ᵥ (fun j => w (some (.inl j))) := by
  simp [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sum_type, matrix]

/-- A prescribed odd model exists exactly when a colorful represented
binary circuit passes through the designated terminal. -/
theorem odd_iff_colorful_terminal_circuit (N : Matrix V V Bit) (a : V → Bit) :
    (∃ x, DirectedProbe.Model N x ∧ a ⬝ᵥ x = 1) ↔
      ∃ w : Column V → Bit, IsCircuit (matrix N a) w ∧ w none ≠ 0 ∧ colorful w := by
  classical
  constructor
  · rintro ⟨x,hx,ha⟩
    let w : Column V → Bit
      | none => 1
      | some (.inl i) => x i
      | some (.inr i) => (N *ᵥ x) i
    have hw : matrix N a *ᵥ w = 0 := by
      funext i
      cases i with
      | none => simp [bottom, w, ha, CharTwo.add_self_eq_zero]
      | some i => simp [top, w, CharTwo.add_self_eq_zero]
    obtain ⟨u, hu, ht, hs⟩ := exists_circuit_through _ none w hw (by simp [w])
    refine ⟨u,hu,ht,?_⟩
    intro i hi
    have xi : x i ≠ 0 := (mem_support w (some (.inl i))).mp (hs ((mem_support _ _).mpr hi))
    by_contra hn
    have hy : (N *ᵥ x) i ≠ 0 :=
      (mem_support w (some (.inr i))).mp (hs ((mem_support _ _).mpr hn))
    exact hy (hx i xi)
  · rintro ⟨w, ⟨_,hw,_⟩,ht,hc⟩
    let x (i : V) := w (some (.inl i))
    refine ⟨x, ?_, ?_⟩
    · intro i hi
      have eq := congrFun hw (some i)
      rw [top, hc i hi, add_zero] at eq
      exact eq
    · have eq := congrFun hw none
      rw [bottom, (bit_eq_zero_or_one _).resolve_left ht] at eq
      apply (bit_eq_zero_or_one _).resolve_left
      intro ha
      change a ⬝ᵥ (fun i => w (some (.inl i))) = 0 at ha
      simp [ha] at eq

end TerminalCircuit
