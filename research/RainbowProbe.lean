import OrderedAffine
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Every feasible point of a matched affine block with external inputs lies
on a total affine solution map through that point. -/
namespace RainbowProbe

open Matrix AffineShortfall
open scoped BigOperators

variable {P : Type*} [AddCommGroup P] [Module Bit P] {n : ℕ}

abbrev ParamTest (P : Type*) [AddCommGroup P] [Module Bit P] (n : ℕ) :=
  Vec n × (P →ᵃ[Bit] Bit)

def atInput (t : P) (g : ParamTest P n) : Test n := (g.1, g.2 t)

def Feasible (C : Fin n → Set (ParamTest P n)) (t : P) (x : Vec n) : Prop :=
  ∀ i, ∃ g ∈ C i, eval (atInput t g) x = 1

private def ParamMixed (C : Set (ParamTest P n)) (g : ParamTest P n) : Prop :=
  g ∈ C ∨ ∃ u ∈ C, ∃ v ∈ C, g = u + v

private theorem mixed_image (t : P) (C : Set (ParamTest P n)) (g : Test n) :
    Mixed (atInput t '' C) g ↔ ∃ f, ParamMixed C f ∧ atInput t f = g := by
  constructor
  · rintro (⟨u, hu, e⟩ | ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩)
    · exact ⟨u, Or.inl hu, e⟩
    · exact ⟨u+v, Or.inr ⟨u, hu, v, hv, rfl⟩, rfl⟩
  · rintro ⟨u, (hu | ⟨p, hp, q, hq, rfl⟩), rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩

/-- A full-rank choice of local slopes guarantees affine interpolation of
every feasible boundary/local pair by a section valid at every boundary. -/
theorem exists_affine_section (C : Fin n → Set (ParamTest P n))
    (base : Fin n → ParamTest P n) (hb : ∀ i, base i ∈ C i)
    (hr : (Matrix.of (fun i j => (base i).1 j)).det ≠ 0)
    (t : P) (x : Vec n) (H : Feasible C t x) :
    ∃ F : P →ᵃ[Bit] Vec n, F t = x ∧ ∀ s, Feasible C s (F s) := by
  classical
  let D (i : Fin n) := atInput t '' C i
  obtain ⟨f, hd, hfx⟩ := model_basis D x (fun i => atInput t (base i))
    (fun i => ⟨base i, hb i, rfl⟩) hr (fun i => by
      obtain ⟨g, hg, eg⟩ := H i
      exact ⟨_, ⟨g, hg, rfl⟩, eg⟩)
  choose g hgm hgf using fun i => (mixed_image t (C i) (f i)).mp (hfx i).1
  let M := slopes f
  let b : P →ᵃ[Bit] Vec n := AffineMap.pi (fun i => AffineMap.const Bit P (1 : Bit) - (g i).2)
  let F : P →ᵃ[Bit] Vec n := M⁻¹.mulVecLin.toAffineMap.comp b
  have solve (s : P) : M *ᵥ (F s) = b s := by
    change M *ᵥ (M⁻¹ *ᵥ b s) = b s
    rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have slopes_eq (i : Fin n) : M i = (g i).1 :=
    (congrArg Prod.fst (hgf i)).symm
  have ev (s : P) (i : Fin n) : eval (atInput s (g i)) (F s) = 1 := by
    have row := congrFun (solve s) i
    change M i ⬝ᵥ (F s) = 1 - (g i).2 s at row
    rw [slopes_eq] at row
    change (g i).1 ⬝ᵥ (F s) + (g i).2 s = 1
    rw [row, sub_add_cancel]
  refine ⟨F, ?_, ?_⟩
  · apply basis_unique hd (fun i => (hfx i).2)
    intro i
    rw [← hgf i]
    exact ev t i
  · intro s i
    have hm := (mixed_image s (C i) (atInput s (g i))).mpr ⟨g i, hgm i, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hh⟩ := mixed_true hm (ev s i)
    exact ⟨u, hu, hh⟩

/-- Propagating only representative boundary points through the true block
fibers preserves all simultaneous affine tests of the same query budget. -/
theorem hits_block {d : ℕ} {S B : Set P} (h : OrderedAffine.Hits d S B)
    (C : Fin n → Set (ParamTest P n))
    (base : Fin n → ParamTest P n) (hb : ∀ i, base i ∈ C i)
    (hr : (Matrix.of (fun i j => (base i).1 j)).det ≠ 0) :
    OrderedAffine.Hits d {p : P × Vec n | p.1 ∈ S ∧ Feasible C p.1 p.2}
      {p : P × Vec n | p.1 ∈ B ∧ Feasible C p.1 p.2} := by
  rintro q ⟨t, x⟩ ⟨ht, hx⟩ hq
  obtain ⟨F, hF, hf⟩ := exists_affine_section C base hb hr t x hx
  let joinMap := (AffineMap.id Bit P).prod F
  have htest (i : Fin d) : ((q i).comp joinMap) t = 1 := by
    change q i (t, F t) = 1
    simpa [hF] using hq i
  obtain ⟨s, hs, ht'⟩ := h (fun i => (q i).comp joinMap) t ht htest
  exact ⟨(s, F s), ⟨hs, hf s⟩, ht'⟩

end RainbowProbe
