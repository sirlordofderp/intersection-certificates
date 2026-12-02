import DirectedProbe
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A common invariant of two directed, arbitrary-width systems forces
agreement of every option label reachable from the probe. -/
namespace ExceptionalDiagonal

open Finset
open AffineShortfall (Bit bit_eq_zero_or_one)
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {J : V → Type*}

abbrev Rows (V : Type*) (J : V → Type*) := (i : V) → J i → V → Bit

def Edge (R : Rows V J) (u v : V) : Prop := u ≠ v ∧ ∃ j, R u j v = 1

def Model (R : Rows V J) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∃ j, (∑ w ∈ s, R i j w) = 0

def Invariant (R : Rows V J) (a : V → Bit) : Prop :=
  ∀ s, Model R s → ∑ w ∈ s, a w = 0

private inductive Trail (E : V → V → Prop) (a : V → Bit) : Finset V → V → Prop
  | root (i : V) (h : a i = 1) : Trail E a {i} i
  | grow {s i} (p : Trail E a s i) (v : V) (fresh : v ∉ s) (zero : a v = 0)
      (arc : E i v) (noSkip : ∀ w ∈ s, w ≠ i → ¬ E w v) :
      Trail E a (insert v s) v

private theorem endpoint_mem {E a s i} (p : Trail (V := V) E a s i) : i ∈ s := by
  cases p <;> simp

/-- Truncate the trail at the first vertex that can reach the new endpoint
in one step. This operation removes forward shortcuts and interior roots. -/
private theorem reach_from_trail {E a s i} (p : Trail (V := V) E a s i) (v : V)
    (hv : v ∈ s ∨ ∃ w ∈ s, E w v) : ∃ t, Trail E a t v := by
  classical
  by_cases hroot : a v = 1
  · exact ⟨_, Trail.root v hroot⟩
  have hz := (bit_eq_zero_or_one (a v)).resolve_right hroot
  induction p with
  | root i hi =>
    by_cases h : v = i
    · subst v; exact ⟨_, Trail.root i hi⟩
    · have he : E i v := by simpa [h] using hv
      exact ⟨_, (Trail.root i hi).grow v (by simpa using h) hz he (by simp)⟩
  | @grow s i p u hu ha he hs ih =>
    by_cases old : v ∈ s ∨ ∃ w ∈ s, E w v
    · exact ih old
    have fresh : v ∉ s := fun h => old (Or.inl h)
    have skip : ∀ w ∈ s, ¬ E w v := fun w hw e => old (Or.inr ⟨w,hw,e⟩)
    let p' := p.grow u hu ha he hs
    by_cases h : v = u
    · subst v; exact ⟨_, p'⟩
    have eu : E u v := by
      rcases hv with hv | ⟨w,hw,ew⟩
      · simp [h, fresh] at hv
      · rcases mem_insert.mp hw with rfl | hw
        · exact ew
        · exact (skip w hw ew).elim
    refine ⟨_, p'.grow v (by simp [h, fresh]) hz eu ?_⟩
    intro w hw hwu
    exact skip w ((mem_insert.mp hw).resolve_left hwu)

private theorem trail_of_reach {E a u v} (hu : a u = 1)
    (h : Relation.ReflTransGen E u v) : ∃ s, Trail (V := V) E a s v := by
  induction h with
  | refl => exact ⟨_, Trail.root _ hu⟩
  | tail _ e ih =>
    obtain ⟨s,p⟩ := ih
    exact reach_from_trail p _ (Or.inr ⟨_,endpoint_mem p,e⟩)

private theorem trail_values (R : Rows V J) {E a s i}
    (edges : ∀ u v, E u v ↔ Edge R u v) (h : Invariant R a) (p : Trail E a s i) :
    (∑ w ∈ s, a w) = 1 ∧
    (∀ u ∈ s, u ≠ i → ∃ j, (∑ w ∈ s, R u j w) = 0) ∧
    (∀ j, (∑ w ∈ s, R i j w) = 1) := by
  classical
  have finish (t : Finset V) (v : V) (odd : (∑ w ∈ t, a w) = 1)
      (inside : ∀ u ∈ t, u ≠ v → ∃ j, (∑ w ∈ t, R u j w) = 0) :
      ∀ j, (∑ w ∈ t, R v j w) = 1 := by
    intro j
    apply (bit_eq_zero_or_one _).resolve_left
    intro zero
    apply zero_ne_one ((h t ?_).symm.trans odd)
    intro u hu
    by_cases e : u = v
    · subst u; exact ⟨j,zero⟩
    · exact inside u hu e
  induction p with
  | root u hu =>
    have odd : (∑ w ∈ ({u} : Finset V), a w) = 1 := by simpa using hu
    exact ⟨odd, by simp, finish _ u odd (by simp)⟩
  | @grow s i p v hf hz he hs ih =>
    obtain ⟨od, inside, tip⟩ := ih
    have odd : (∑ w ∈ insert v s, a w) = 1 := by simp [sum_insert hf, hz, od]
    have good (u) (hu : u ∈ insert v s) (hne : u ≠ v) :
        ∃ j, (∑ w ∈ insert v s, R u j w) = 0 := by
      have hus := (mem_insert.mp hu).resolve_left hne
      by_cases eq : u = i
      · subst u
        obtain ⟨j,hj⟩ := ((edges i v).mp he).2
        exact ⟨j, by rw [sum_insert hf, hj, tip j, CharTwo.add_self_eq_zero]⟩
      · obtain ⟨j,hj⟩ := inside u hus eq
        have z : R u j v = 0 := (bit_eq_zero_or_one _).resolve_right
          (fun e => hs u hus eq ((edges u v).mpr ⟨hne,j,e⟩))
        exact ⟨j, by rw [sum_insert hf, z, hj, zero_add]⟩
    exact ⟨odd, good, finish _ v odd good⟩

/-- With off-diagonal options fixed, any two labelings that both annihilate
a probe coincide on all option labels reachable from its support. -/
theorem labels_agree_of_common_invariant (R T : Rows V J) (a : V → Bit)
    (same : ∀ u j v, u ≠ v → R u j v = T u j v)
    (hr : Invariant R a) (ht : Invariant T a)
    {u v : V} (hu : a u = 1) (reach : Relation.ReflTransGen (Edge R) u v) (j : J v) :
    R v j v = T v j v := by
  classical
  obtain ⟨s,p⟩ := trail_of_reach hu reach
  have edges (w k : V) : Edge R w k ↔ Edge T w k := by
    unfold Edge
    by_cases ne : w = k
    · simp [ne]
    · exact and_congr_right fun _ => exists_congr fun opt => by rw [same w opt k ne]
  have r := (trail_values R (fun _ _ => Iff.rfl) hr p).2.2 j
  have t := (trail_values T edges ht p).2.2 j
  have common : (∑ w ∈ s.erase v, R v j w) = ∑ w ∈ s.erase v, T v j w :=
    sum_congr rfl fun w hw => same v j w (ne_of_mem_erase hw).symm
  rw [← add_sum_erase s (R v j) (endpoint_mem p), common] at r
  rw [← add_sum_erase s (T v j) (endpoint_mem p)] at t
  exact add_right_cancel (r.trans t.symm)

/-- If a reachable option label changes, some actual support in the two
contexts is odd for the prescribed probe. -/
theorem odd_of_reachable_change (R T : Rows V J) (a : V → Bit)
    (same : ∀ u j v, u ≠ v → R u j v = T u j v)
    {u v : V} (hu : a u = 1) (reach : Relation.ReflTransGen (Edge R) u v)
    (j : J v) (change : R v j v ≠ T v j v) :
    ∃ s, (Model R s ∨ Model T s) ∧ (∑ w ∈ s, a w) = 1 := by
  classical
  by_contra! no
  have hR : Invariant R a := fun s h =>
    (bit_eq_zero_or_one _).resolve_right (no s (Or.inl h))
  have hT : Invariant T a := fun s h =>
    (bit_eq_zero_or_one _).resolve_right (no s (Or.inr h))
  exact change (labels_agree_of_common_invariant R T a same hR hT hu reach j)

/-- The part of the system upstream of any changed label. -/
def Upstream (R T : Rows V J) (u : V) : Prop :=
  ∃ v, Relation.ReflTransGen (Edge R) u v ∧ ∃ j, R v j v ≠ T v j v

/-- Exact common annihilator, including disconnected systems. On the
upstream coordinates every common invariant vanishes, and the remaining
test is precisely invariance on the common successor-closed subsystem. -/
theorem common_invariant_iff (R T : Rows V J) (a : V → Bit)
    (same : ∀ u j v, u ≠ v → R u j v = T u j v) :
    Invariant R a ∧ Invariant T a ↔
      (∀ u, Upstream R T u → a u = 0) ∧
      (∀ s : Finset V, (∀ w ∈ s, ¬ Upstream R T w) → Model R s → (∑ w ∈ s, a w) = 0) := by
  classical
  constructor
  · rintro ⟨hr,ht⟩
    refine ⟨?_, fun s _ => hr s⟩
    rintro u ⟨v,reach,j,change⟩
    exact (bit_eq_zero_or_one _).resolve_right fun hu =>
      change (labels_agree_of_common_invariant R T a same hr ht hu reach j)
  · rintro ⟨zero,localInv⟩
    have split (s : Finset V) (hs : Model R s ∨ Model T s) : (∑ w ∈ s, a w) = 0 := by
      let t := s.filter (fun w => ¬ Upstream R T w)
      have sub : t ⊆ s := filter_subset _ _
      have outside (w) (hw : w ∈ t) : ¬ Upstream R T w := (mem_filter.mp hw).2
      have removed (w) (hsw : w ∈ s) (htw : w ∉ t) : Upstream R T w := by
        by_contra hn
        exact htw (mem_filter.mpr ⟨hsw, hn⟩)
      have model : Model R t := by
        intro u hu
        have hclear := outside u hu
        have common (j : J u) (w : V) : R u j w = T u j w := by
          by_cases e : w = u
          · subst w
            by_contra h
            exact hclear ⟨u, .refl, j, h⟩
          · exact same u j w (Ne.symm e)
        have hrow : ∃ j, (∑ w ∈ s, R u j w) = 0 := by
          rcases hs with h | h
          · exact h u (sub hu)
          · obtain ⟨j,hj⟩ := h u (sub hu)
            exact ⟨j, (sum_congr rfl fun w _ => common j w).trans hj⟩
        obtain ⟨j,hj⟩ := hrow
        refine ⟨j, (sum_subset sub ?_).trans hj⟩
        intro w hws hwt
        obtain ⟨v,reach,k,change⟩ := removed w hws hwt
        have ne : u ≠ w := fun eq => hwt (eq ▸ hu)
        exact (bit_eq_zero_or_one _).resolve_right fun e =>
          hclear ⟨v, Relation.ReflTransGen.head (show Edge R u w from ⟨ne,j,e⟩) reach, k, change⟩
      exact (sum_subset sub (fun w hs' ht' => zero w (removed w hs' ht'))).symm.trans
        (localInv t outside model)
    exact ⟨fun s hs => split s (Or.inl hs), fun s hs => split s (Or.inr hs)⟩

def point (s : Finset V) : V → Bit := ∑ i ∈ s, Pi.single i 1

def hull (P : Finset V → Prop) : Submodule Bit (V → Bit) :=
  Submodule.span Bit (point '' {s | P s})

private theorem hull_le_ker (P : Finset V → Prop) (f : (V → Bit) →ₗ[Bit] Bit) :
    hull P ≤ LinearMap.ker f ↔ ∀ s, P s → (∑ i ∈ s, f (Pi.single i 1)) = 0 := by
  rw [hull, Submodule.span_le]
  constructor
  · intro h s hs
    have hzero : f (point s) = 0 := h ⟨s,hs,rfl⟩
    simpa [point, map_sum] using hzero
  · rintro h _ ⟨s,hs,rfl⟩
    change f (point s) = 0
    simpa [point, map_sum] using h s hs

/-- The primal decomposition of the joint span. The two summands have
disjoint coordinate supports. No connectivity assumption is required. -/
theorem joint_span_eq (R T : Rows V J)
    (same : ∀ u j v, u ≠ v → R u j v = T u j v) :
    hull (fun s => Model R s ∨ Model T s) =
      Submodule.span Bit ((fun u => Pi.single u (1 : Bit)) '' {u | Upstream R T u}) ⊔
      hull (fun s => (∀ w ∈ s, ¬ Upstream R T w) ∧ Model R s) := by
  let L := hull (fun s => Model R s ∨ Model T s)
  let U := Submodule.span Bit ((fun u => Pi.single u (1 : Bit)) '' {u | Upstream R T u})
  let C := hull (fun s => (∀ w ∈ s, ¬ Upstream R T w) ∧ Model R s)
  change L = U ⊔ C
  have equiv (f : (V → Bit) →ₗ[Bit] Bit) : L ≤ LinearMap.ker f ↔ U ⊔ C ≤ LinearMap.ker f := by
    let a (i : V) := f (Pi.single i 1)
    have l : L ≤ LinearMap.ker f ↔ Invariant R a ∧ Invariant T a := by
      dsimp only [L]
      rw [hull_le_ker]
      exact ⟨fun h => ⟨fun s hs => h s (.inl hs), fun s hs => h s (.inr hs)⟩,
        fun ⟨hr,ht⟩ s hs => hs.elim (hr s) (ht s)⟩
    rw [l, common_invariant_iff R T a same, sup_le_iff]
    dsimp only [C, U]
    rw [hull_le_ker, Submodule.span_le]
    exact and_congr
      ⟨fun h _ ⟨u,hu,eq⟩ => eq ▸ h u hu, fun h u hu => h ⟨u,hu,rfl⟩⟩
      ⟨fun h s ⟨hc,hm⟩ => h s hc hm, fun h s hc hm => h s ⟨hc,hm⟩⟩
  apply le_antisymm
  · intro x hx
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hf ((equiv f).mpr hker hx)
  · intro x hx
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hf ((equiv f).mp hker hx)

end ExceptionalDiagonal
