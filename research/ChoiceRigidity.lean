import Rigidity

/-! Diagonal rigidity for an arbitrary collection of independently labeled
row options, including empty collections. -/
namespace ChoiceRigidity

open Finset AffineShortfall
open scoped BigOperators

variable {V : Type*} {J : V → Type*}

abbrev Rows (V : Type*) (J : V → Type*) := (i : V) → J i → V → Bit

noncomputable def unionGraph (A : Rows V J) (i j : V) : Bit := by
  classical exact if ∃ o, A i o j = 1 then 1 else 0

theorem arc_iff (A : Rows V J) (i j : V) :
    unionGraph A i j = 1 ↔ ∃ o, A i o j = 1 := by
  classical
  simp [unionGraph]

def SplitIncoming (A : Rows V J) : Prop :=
  ∃ u, ∃ o : J u, ∃ v w, unionGraph A v u = 1 ∧ unionGraph A w u = 1 ∧
    A u o v = 1 ∧ A u o w = 0

def Model (A : Rows V J) (d : (i : V) → J i → Bit) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∃ o, (∑ j ∈ s, A i o j) = d i o

def Invariant (A : Rows V J) (d : (i : V) → J i → Bit) (a : V → Bit) : Prop :=
  ∀ s, Model A d s → (∑ i ∈ s, a i) = 0

def AlwaysOdd (A : Rows V J) : Prop :=
  ∃ a : V → Bit, ∀ d : (i : V) → J i → Bit, ∃ s, Model A d s ∧ (∑ i ∈ s, a i) = 1

/-- One fixed row choice suffices to transfer any uniformly successful probe.
Rows where no choice was made are assigned a zero row and a label of one. -/
def select (A : Rows V J) (p : (i : V) → Option (J i)) (i j : V) : Bit :=
  (p i).elim 0 fun o => A i o j

def selectLabel (p : (i : V) → Option (J i)) (d : (i : V) → J i → Bit) (i : V) : Bit :=
  (p i).elim 1 (d i)

theorem model_of_selection (A : Rows V J) (p : (i : V) → Option (J i))
    (d : (i : V) → J i → Bit) (s : Finset V) (hs : Rigidity.Model (select A p) (selectLabel p d) s) :
    Model A d s := by
  intro i hi
  have row := hs i hi
  cases eq : p i with
  | none => simp [select,selectLabel,eq] at row
  | some o => exact ⟨o,by simpa [select,selectLabel,eq] using row⟩

theorem of_selection (A : Rows V J) (p : (i : V) → Option (J i))
    (h : Rigidity.AlwaysOdd (select A p)) : AlwaysOdd A := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun d => ?_⟩
  obtain ⟨s,hs,odd⟩ := ha (selectLabel p d)
  exact ⟨s, model_of_selection _ p _ _ hs, odd⟩

theorem select_loop (A : Rows V J) (p : (i : V) → Option (J i))
    (loop : ∀ i o, A i o i = 0) (i : V) : select A p i i = 0 := by
  cases e : p i <;> simp [select,e,loop]

private theorem select_arc (A : Rows V J) (p : (i : V) → Option (J i))
    {i j : V} (arc : select A p i j = 1) : unionGraph A i j = 1 := by
  cases e : p i with
  | none => simp [select,e] at arc
  | some o => exact (arc_iff A _ _).mpr ⟨o,by simpa [select,e] using arc⟩

theorem split_selection (A : Rows V J) (loop : ∀ i o, A i o i = 0)
    (split : SplitIncoming A) : ∃ p, Rigidity.Fork (select A p) := by
  classical
  obtain ⟨u,ou,v,w,vu,wu,uv,uw⟩ := split
  obtain ⟨ov,vu⟩ := (arc_iff A _ _).mp vu
  obtain ⟨ow,wu⟩ := (arc_iff A _ _).mp wu
  have vu' : v ≠ u := by rintro rfl; simp [loop] at vu
  have wu' : w ≠ u := by rintro rfl; simp [loop] at wu
  have wv : w ≠ v := by rintro rfl; simp [uw] at uv
  let p := Function.update (Function.update (Function.update
    (fun i : V => (none : Option (J i))) w (some ow)) v (some ov)) u (some ou)
  refine ⟨p, ?_⟩
  exact ⟨u,v,w, by simpa [p,select] using uv, by simpa [p,select,vu'] using vu,
    by simpa [p,select,wu',wv] using wu, by simpa [p,select] using uw⟩

theorem split_always_odd (A : Rows V J) (loop : ∀ i o, A i o i = 0)
    (split : SplitIncoming A) : AlwaysOdd A := by
  classical
  obtain ⟨p,f⟩ := split_selection A loop split
  exact of_selection A p (Rigidity.fork_always_odd _ (select_loop A p loop) f)

theorem cycle_selection (A : Rows V J)
    (cycle : Rigidity.BareCycle (unionGraph A)) : ∃ p, Rigidity.BareCycle (select A p) := by
  classical
  obtain ⟨s,hn,bare,sinkless⟩ := cycle
  have pick (i : V) (hi : i ∈ s) : ∃ o : J i, ∃ j ∈ s, A i o j = 1 := by
    obtain ⟨j,hj,arc⟩ := sinkless i hi
    obtain ⟨o,e⟩ := (arc_iff A _ _).mp arc
    exact ⟨o,j,hj,e⟩
  let p (i : V) : Option (J i) := if hi : i ∈ s then some (pick i hi).choose else none
  refine ⟨p, ?_⟩
  refine ⟨s,hn, ?_, ?_⟩
  · rintro i hi ⟨j, ij, ji⟩
    exact bare i hi ⟨j, select_arc A p ij, select_arc A p ji⟩
  · intro i hi
    obtain ⟨j,hj,ij⟩ := (pick i hi).choose_spec
    exact ⟨j,hj,by simpa [select,p,hi] using ij⟩

theorem cycle_always_odd (A : Rows V J) (loop : ∀ i o, A i o i = 0)
    (cycle : Rigidity.BareCycle (unionGraph A)) : AlwaysOdd A := by
  classical
  obtain ⟨p,c⟩ := cycle_selection A cycle
  exact of_selection A p (Rigidity.cycle_always_odd _ (select_loop A p loop) c)

/-- Without either obstruction, an option at a paired vertex is assigned
the probe bit precisely when it covers all incoming neighbors. All other
option labels are one. This shields the probe on every feasible support. -/
theorem shielding (A : Rows V J) (loop : ∀ i o, A i o i = 0)
    (noSplit : ¬ SplitIncoming A) (noCycle : ¬ Rigidity.BareCycle (unionGraph A))
    (a : V → Bit) : ∃ d, Invariant A d a := by
  classical
  let G := unionGraph A
  let Covers (i : V) (o : J i) := ∀ j, G j i = 1 → A i o j = 1
  have covers {i v : V} (o : J i) (vi : G v i = 1) (iv : A i o v = 1) : Covers i o := by
    intro w wi
    exact (bit_eq_zero_or_one _).resolve_left (fun iw => noSplit ⟨i,o,v,w,vi,wi,iv,iw⟩)
  have back {i j : V} (pair : Rigidity.Paired G j) (ij : G i j = 1) : G j i = 1 := by
    obtain ⟨k,jk,kj⟩ := pair
    obtain ⟨o,jo⟩ := (arc_iff A _ _).mp jk
    exact (arc_iff A _ _).mpr ⟨o, covers o kj jo i ij⟩
  let d (i : V) (o : J i) : Bit := if Rigidity.Paired G i ∧ Covers i o then a i else 1
  refine ⟨d, ?_⟩
  intro s hs
  have paired (i : V) (hi : i ∈ s) : Rigidity.Paired G i := by
    by_contra hp
    let t := s.filter (fun j => ¬ Rigidity.Paired G j)
    have hit {j} (h : j ∈ t) := mem_filter.mp h
    apply noCycle
    refine ⟨t,⟨i,mem_filter.mpr ⟨hi,hp⟩⟩,fun j hj => (hit hj).2,?_⟩
    intro j hj
    obtain ⟨hjs,hjp⟩ := hit hj
    obtain ⟨o,ho⟩ := hs j hjs
    have odd := ho.trans (show d j o = 1 by simp [d,hjp])
    obtain ⟨k,hk,one⟩ : ∃ k ∈ s, A j o k = 1 := by
      by_contra! hn
      exact zero_ne_one ((sum_eq_zero (fun k hk => (bit_eq_zero_or_one _).resolve_right (hn k hk))).symm.trans odd)
    have jk : G j k = 1 := (arc_iff A _ _).mpr ⟨o,one⟩
    exact ⟨k,mem_filter.mpr ⟨hk,fun kp => hjp ⟨k,jk,back kp jk⟩⟩,jk⟩
  have eqrow (i : V) (hi : i ∈ s) : (∑ j ∈ s, G i j) = a i := by
    obtain ⟨o,ho⟩ := hs i hi
    have full : Covers i o := by
      by_contra h
      have z : (∑ j ∈ s, A i o j) = 0 := by
        apply sum_eq_zero
        intro k hk
        apply (bit_eq_zero_or_one _).resolve_right
        intro ik
        have g : G i k = 1 := (arc_iff A _ _).mpr ⟨o,ik⟩
        exact h (covers o (back (paired k hk) g) ik)
      exact zero_ne_one (z.symm.trans (ho.trans (by simp [d,h])))
    have eq (k : V) (hk : k ∈ s) : G i k = A i o k := by
      rcases bit_eq_zero_or_one (G i k) with z | e
      · exact z.trans ((bit_eq_zero_or_one _).resolve_right
          (fun g => zero_ne_one (z.symm.trans ((arc_iff A _ _).mpr ⟨o,g⟩)))).symm
      · exact e.trans (full k (back (paired k hk) e)).symm
    exact (sum_congr rfl eq).trans (ho.trans (by simp [d, paired i hi, full]))
  have gz (i : V) : G i i = 0 := (bit_eq_zero_or_one _).resolve_right fun e => by
    obtain ⟨o,ho⟩ := (arc_iff A _ _).mp e
    simp [loop] at ho
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, G i j := sum_congr rfl fun i hi => (eqrow i hi).symm
    _ = 0 := Rigidity.alternating G gz s fun i hi j hj => by
      rcases bit_eq_zero_or_one (G i j) with h | h
      · have hz := (bit_eq_zero_or_one (G j i)).resolve_right (fun e => zero_ne_one
            (h.symm.trans (back (paired i hi) e)))
        exact h.trans hz.symm
      · exact h.trans (back (paired j hj) h).symm

/-- Exact arbitrary-width classification. No finiteness or nonemptiness
assumption on an option group is needed, and every diagonal option label
can vary independently. -/
theorem always_odd_iff (A : Rows V J) (loop : ∀ i o, A i o i = 0) :
    AlwaysOdd A ↔ SplitIncoming A ∨ Rigidity.BareCycle (unionGraph A) := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    by_contra! hn
    obtain ⟨d,hd⟩ := shielding A loop hn.1 hn.2 a
    obtain ⟨s,hs,odd⟩ := ha d
    exact zero_ne_one ((hd s hs).symm.trans odd)
  · rintro (split | cycle)
    · exact split_always_odd A loop split
    · exact cycle_always_odd A loop cycle

end ChoiceRigidity
