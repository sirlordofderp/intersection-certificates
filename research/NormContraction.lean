import HighRankPadding

/-! Identities for recovering a hidden norm fiber and for obstructing the recovery. -/
namespace NormContraction

variable {K : Type*} [Field K]
def detPair (p q : K × K) : K := p.1*q.2 + q.1*p.2
def twistedPair (p q : K × K) : K := p.1^2*q.2 + q.1^2*p.2

/-- Self-adjointness for the field-valued determinant already forces a field-linear shape. -/
theorem determinant_shape (A : K × K → K × K)
    (adj : ∀ p q, detPair (A p) q = detPair p (A q)) :
    ∃ a b c : K, ∀ u v, A (u,v) = (a*u+b*v, c*u+a*v) := by
  have diagonal : (A (1,0)).1 = (A (0,1)).2 := by
    simpa [detPair] using adj (1,0) (0,1)
  refine ⟨(A (1,0)).1, (A (0,1)).1, (A (1,0)).2, fun u v => Prod.ext ?_ ?_⟩
  · simpa [detPair, ← diagonal, mul_comm u] using adj (u,v) (0,1)
  · simpa [detPair, mul_comm u] using adj (u,v) (1,0)

variable [CharP K 2]

/-- A nontrivial trace on the alternating Gold polar detects its coefficient. -/
theorem trace_twist_faithful (tr : K →+ ZMod 2) (square : ∀ z, tr (z^2) = tr z)
    (detect : ∀ c, (∀ z, tr (c*z) = 0) → c = 0)
    (onto : Function.Surjective (fun z : K => z^2))
    (large : ∃ z : K, z^4 ≠ z) (k : K)
    (swaps : ∀ x y : K, tr (k*x^2*y) = tr (k*y^2*x)) : k = 0 := by
  have h (x : K) : (k*x^2)^2 + k*x = 0 := by
    apply detect
    intro z
    obtain ⟨y,rfl⟩ := onto z
    rw [add_mul, map_add, ← mul_pow, square, CharTwo.add_eq_zero]
    convert swaps x y using 2
    ring
  have kk : k^2 = k := by simpa [CharTwo.add_eq_zero] using h 1
  have alt : k*(k-1) = 0 := by linear_combination kk
  rcases mul_eq_zero.mp alt with done | one
  · exact done
  · have he : k=1 := sub_eq_zero.mp one
    obtain ⟨z,hz⟩ := large
    exfalso
    apply hz
    simpa [he, ← pow_mul, CharTwo.add_eq_zero] using h z

/-- One clean nonzero masked coordinate reduces the common self-adjoints on the
two field axes to zero and identity, without any assumption of K-linearity. -/
theorem clean_mask_rigidity (tr : K →+ ZMod 2) (square : ∀ z, tr (z^2) = tr z)
    (detect : ∀ c, (∀ z, tr (c*z) = 0) → c = 0)
    (onto : Function.Surjective (fun z : K => z^2))
    (large : ∃ z : K, z^4 ≠ z) (β : K) (live : β ≠ 0) (A : K × K → K × K)
    (adj : ∀ p q, detPair (A p) q = detPair p (A q))
    (mask : ∀ p q, tr (β*twistedPair (A p) q) = tr (β*twistedPair p (A q))) :
    (∀ p, A p = 0) ∨ ∀ p, A p = p := by
  obtain ⟨a,b,c,shape⟩ := determinant_shape A adj
  have hb : β*b^2 = 0 := by
    apply trace_twist_faithful tr square detect onto large
    intro x y
    have e := mask (0,x) (0,y)
    simp [twistedPair, shape] at e
    convert e using 2 <;> ring
  have hc : β*c = 0 := by
    apply trace_twist_faithful tr square detect onto large
    intro x y
    have e := (mask (x,0) (y,0)).symm
    simp [twistedPair, shape] at e
    convert e using 2 <;> ring
  have b0 : b = 0 := by simpa using (mul_eq_zero.mp hb).resolve_left live
  have c0 := (mul_eq_zero.mp hc).resolve_left live
  have ha : β*(a^2+a) = 0 := by
    apply detect
    intro y
    have e := mask (1,0) (0,y)
    simp [twistedPair, shape] at e
    rw [mul_add, add_mul, map_add, CharTwo.add_eq_zero]
    convert e using 2 <;> ring
  have aa := CharTwo.add_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left live)
  have alt : a*(a-1) = 0 := by linear_combination aa
  rcases mul_eq_zero.mp alt with a0 | a1
  · exact Or.inl (fun ⟨u,v⟩ => by simp [shape, b0, c0, a0])
  · exact Or.inr (fun ⟨u,v⟩ => by simp [shape, b0, c0, sub_eq_zero.mp a1])

/-- These derivations act only on the norm output; the masked cross term cancels. -/
theorem separating_derivation (a : K) (p q : K × K) :
    let A := fun r : K × K => (a*r.1, a^2*r.2)
    (detPair (A p) q + detPair p (A q), twistedPair (A p) q + twistedPair p (A q)) =
      ((a+a^2)*detPair p q, 0) := by
  dsimp [detPair, twistedPair]
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    rw [CharTwo.add_eq_zero]
    ring

/-- The polynomial actually tested on the recovered two-axis chart has a
singleton central fiber whenever the one-variable root test fails. -/
theorem translated_norm_fiber (a b l k u v : K) (ha : a ≠ 0)
    (noRoot : ∀ z : K, a*z^2+z+b ≠ 0) :
    let f := fun x y : K => a*x^2+x*y+b*y^2+l*x+k*y
    f u v = f k l ↔ u = k ∧ v = l := by
  dsimp
  have nonsplit (z : K) (bad : z^2+z+a*b=0) : False := by
    apply noRoot (z/a)
    field_simp [ha]
    linear_combination bad
  have delta : a*(a*u^2+u*v+b*v^2+l*u+k*v - (a*k^2+k*l+b*l^2+l*k+k*l)) =
      (a*(u-k))^2 + (a*(u-k))*(v-l) + a*b*(v-l)^2 := by
    simp only [sub_eq_add_neg, CharTwo.neg_eq, CharTwo.add_sq]
    ring_nf
    simp [show (3 : K) = 1 by rw [show (3 : K) = 2+1 by norm_num, CharTwo.two_eq_zero, zero_add],
      CharTwo.two_eq_zero]
  constructor
  · intro e
    rw [e, sub_self, mul_zero] at delta
    obtain ⟨x,y⟩ := (HighRankPadding.norm_test _ _ _ nonsplit).mp delta.symm
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left ha), sub_eq_zero.mp y⟩
  · rintro ⟨rfl,rfl⟩
    rfl

omit [CharP K 2] in
/-- Two independent pin functions force any scalar-valued normalized
self-adjoint component to vanish. The test uses all input pairs. -/
theorem two_pin_rigidity {V : Type*} (g l r : V → K) (p q : V)
    (lp : l p = 1) (rp : r p = 0) (rq : r q = 1)
    (left : ∀ x y, g x * l y = l x * g y)
    (right : ∀ x y, g x * r y = r x * g y) : ∀ x, g x = 0 := by
  have base : g p = 0 := by simpa [rp,rq] using right p q
  intro x
  simpa [lp,base] using left x p

omit [CharP K 2] in
/-- The clean field-valued polar forces the projected action to factor through
the padding plane even in a larger system with arbitrary source coordinates. -/
theorem pad_action_descends {X : Type*} [Zero X] (A : X × (K × K) → X × (K × K))
    (adj : ∀ p q, detPair (A p).2 q.2 = detPair p.2 (A q).2) (p : X × (K × K)) :
    (A p).2 = (A (0,p.2)).2 := by
  have h (t : K × K) : detPair (A p).2 t = detPair (A (0,p.2)).2 t :=
    (adj p (0,t)).trans (adj (0,p.2) (0,t)).symm
  exact Prod.ext (by simpa [detPair] using h (0,1)) (by simpa [detPair] using h (1,0))

def pinPair {I : Type*} (i : I) (l : K × K → ZMod 2) (η : K →+ ZMod 2)
    (p q : (I → ZMod 2) × (K × K)) : ZMod 2 :=
  η (twistedPair p.2 q.2) + p.1 i * l q.2 + q.1 i * l p.2

/-- Rigidity of the whole mixed pencil, including all source coordinates. Extra
source equations may be arbitrary. Every common self-adjoint is zero or identity. -/
theorem coupled_rigidity {I : Type*} (tr : K →+ ZMod 2) (square : ∀ z, tr (z^2) = tr z)
    (detect : ∀ c, (∀ z, tr (c*z) = 0) → c = 0)
    (onto : Function.Surjective (fun z : K => z^2)) (large : ∃ z : K, z^4 ≠ z)
    (β : K) (live : β ≠ 0) (l : Bool → K × K → ZMod 2) (l0 : ∀ j, l j 0 = 0)
    (p q : K × K) (lp : l false p = 1) (rp : l true p = 0) (rq : l true q = 1)
    (η : I → Bool → K →+ ZMod 2) (A : (I → ZMod 2) × (K × K) → (I → ZMod 2) × (K × K))
    (adj : ∀ x y, detPair (A x).2 y.2 = detPair x.2 (A y).2)
    (clean : ∀ x y, tr (β*twistedPair (A x).2 y.2) = tr (β*twistedPair x.2 (A y).2))
    (pins : ∀ i j x y, pinPair i (l j) (η i j) (A x) y = pinPair i (l j) (η i j) x (A y)) :
    (∀ x, A x = 0) ∨ ∀ x, A x = x := by
  let T := fun v : K × K => (A (0,v)).2
  have action := clean_mask_rigidity tr square detect onto large β live T
    (fun v w => adj (0,v) (0,w)) (fun v w => clean (0,v) (0,w))
  have kill (c : ZMod 2) (i : I)
      (eqs : ∀ j x y, ((A x).1 i - c*x.1 i)*l j y.2 = l j x.2*((A y).1 i - c*y.1 i)) :
      ∀ x, (A x).1 i = c*x.1 i := by
    intro x
    apply sub_eq_zero.mp
    exact two_pin_rigidity (fun z => (A z).1 i - c*z.1 i) (fun z => l false z.2)
      (fun z => l true z.2) (0,p) (0,q) lp rp rq (eqs false) (eqs true) x
  rcases action with zero | identity
  · have h x : (A x).2 = 0 := (pad_action_descends A adj x).trans (zero x.2)
    left
    intro x
    apply Prod.ext _ (h x)
    funext i
    have k := kill 0 i (fun j u v => by
      have e := pins i j u v
      simp [pinPair, h, l0, twistedPair, mul_comm] at e ⊢
      exact e) x
    simpa using k
  · have h x : (A x).2 = x.2 := (pad_action_descends A adj x).trans (identity x.2)
    right
    intro x
    apply Prod.ext _ (h x)
    funext i
    have k := kill 1 i (fun j u v => by
      have e := pins i j u v
      simp only [pinPair, h] at e
      simp only [one_mul]
      linear_combination e) x
    simpa using k

/-- A trace-product test that separates two blocks somewhere in a spanned
space already separates them on a pair of generators. -/
theorem basis_pair_separates {R V W : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (b : V →ₗ[R] V →ₗ[R] W) (S : Set V)
    (common : Submodule R W) {x y : V} (hx : x ∈ Submodule.span R S)
    (hy : y ∈ Submodule.span R S) (diff : b x y ∉ common) :
    ∃ u ∈ S, ∃ v ∈ S, b u v ∉ common := by
  by_contra! allPairs
  apply diff
  have first : Submodule.span R S ≤ common.comap (b.flip y) := by
    apply Submodule.span_le.mpr
    intro u hu
    have second : Submodule.span R S ≤ common.comap (b u) :=
      Submodule.span_le.mpr (fun v hv => allPairs u hu v hv)
    exact second hy
  exact first hx

/-- The images of normalized generator operators recover the source subspace
once they span a projector onto it. -/
theorem normalized_images {R V : Type*} [Field R] [AddCommGroup V] [Module R V]
    (S : Set (V →ₗ[R] V)) (H : Submodule R V) (into : ∀ f ∈ S, LinearMap.range f ≤ H)
    (P : V →ₗ[R] V) (generated : P ∈ Submodule.span R S) (covers : H ≤ LinearMap.range P) :
    (⨆ f : S, LinearMap.range f.val) = H := by
  refine le_antisymm ?_ ?_
  · exact iSup_le (fun (f : S) => into f.val f.property)
  apply le_trans covers
  rintro z ⟨v,rfl⟩
  let U : Submodule R V := ⨆ f : S, LinearMap.range f.val
  have allOps : Submodule.span R S ≤ U.comap (LinearMap.applyₗ (R := R) v) := by
    apply Submodule.span_le.mpr
    intro f hf
    have inside : LinearMap.range f ≤ U := le_iSup (fun g : S => LinearMap.range g.val) ⟨f,hf⟩
    exact inside ⟨v,rfl⟩
  exact allOps generated

end NormContraction
