import DirectedProbe

/-! When does every binary probe admit a diagonal labeling that shields it?
A reciprocal pair with a one-way incoming edge, or a sinkless subset on
unpaired vertices, is exactly the obstruction. -/
namespace Rigidity

open Finset AffineShortfall
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def Paired (A : V → V → Bit) (u : V) : Prop :=
  ∃ v, A u v = 1 ∧ A v u = 1

def Fork (A : V → V → Bit) : Prop :=
  ∃ u v w, A u v = 1 ∧ A v u = 1 ∧ A w u = 1 ∧ A u w = 0

def Sinkless (A : V → V → Bit) (s : Finset V) : Prop :=
  ∀ i ∈ s, ∃ j ∈ s, A i j = 1

def BareCycle (A : V → V → Bit) : Prop :=
  ∃ s : Finset V, s.Nonempty ∧ (∀ i ∈ s, ¬ Paired A i) ∧ Sinkless A s

def Model (A : V → V → Bit) (d : V → Bit) (s : Finset V) : Prop :=
  ∀ i ∈ s, (∑ j ∈ s, A i j) = d i

def Invariant (A : V → V → Bit) (d a : V → Bit) : Prop :=
  ∀ s, Model A d s → (∑ i ∈ s, a i) = 0

-- A support meets a probe iff its parity equals one in the binary field.
def AlwaysOdd (A : V → V → Bit) : Prop :=
  ∃ a : V → Bit, ∀ d : V → Bit, ∃ s, Model A d s ∧ (∑ i ∈ s, a i) = 1

theorem alternating (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (s : Finset V) (sym : ∀ i ∈ s, ∀ j ∈ s, A i j = A j i) :
    (∑ i ∈ s, ∑ j ∈ s, A i j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have sy (u) (hu : u ∈ s) (v) (hv : v ∈ s) := sym u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    have rev (u) (hu : u ∈ s) := sym u (mem_insert_of_mem hu) i (mem_insert_self _ _)
    simp only [sum_insert hi, loop, zero_add, sum_add_distrib, ih sy, add_zero]
    rw [sum_congr rfl rev]
    exact CharTwo.add_self_eq_zero _

/-- If neither obstruction occurs, a shielding diagonal is explicit: it
equals the probe on paired vertices and one on unpaired vertices. -/
theorem shielding (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (hf : ¬ Fork A) (hc : ¬ BareCycle A) (a : V → Bit) :
    ∃ d, Invariant A d a := by
  classical
  let d (i : V) := if Paired A i then a i else 1
  refine ⟨d, ?_⟩
  intro s hs
  have back (i j : V) (hp : Paired A j) (e : A i j = 1) : A j i = 1 := by
    obtain ⟨k,jk,kj⟩ := hp
    exact (bit_eq_zero_or_one _).resolve_left (fun h => hf ⟨j,k,i,jk,kj,e,h⟩)
  have paired (i : V) (hi : i ∈ s) : Paired A i := by
    by_contra hp
    let t := s.filter (fun u => ¬ Paired A u)
    have hit {j} (h : j ∈ t) := mem_filter.mp h
    apply hc
    refine ⟨t, ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩, fun j hj => (hit hj).2, ?_⟩
    intro j hj
    obtain ⟨hjs,hjp⟩ := hit hj
    have hsum : (∑ k ∈ s, A j k) = 1 := (hs j hjs).trans (by simp [d,hjp])
    obtain ⟨k,hk,one⟩ : ∃ k ∈ s, A j k = 1 := by
      by_contra! hn
      exact zero_ne_one ((sum_eq_zero (fun k hk => (bit_eq_zero_or_one _).resolve_right (hn k hk))).symm.trans hsum)
    refine ⟨k,mem_filter.mpr ⟨hk,fun kp => hjp ⟨k,one,back j k kp one⟩⟩,one⟩
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, A i j := sum_congr rfl fun i hi =>
      (show d i = a i by simp [d, paired i hi]).symm.trans (hs i hi).symm
    _ = 0 := alternating A loop s fun i hi j hj => by
      rcases bit_eq_zero_or_one (A i j) with h | h
      · have hz := (bit_eq_zero_or_one (A j i)).resolve_right (fun e => zero_ne_one (h.symm.trans (back j i (paired i hi) e)))
        exact h.trans hz.symm
      · exact h.trans (back i j (paired j hj) h).symm

omit [DecidableEq V] in
private theorem nonshield (A : V → V → Bit) (a : V → Bit) (h : ∀ d, ¬ Invariant A d a) :
    AlwaysOdd A := by
  classical
  refine ⟨a,fun d => ?_⟩
  by_contra! hn
  exact h d (fun s hs => (bit_eq_zero_or_one _).resolve_right (hn s hs))

omit [DecidableEq V] in
private theorem label_one {A : V → V → Bit} (loop : ∀ i, A i i = 0)
    {a d : V → Bit} (h : Invariant A d a) {i : V} (hi : a i = 1) : d i = 1 := by
  apply (bit_eq_zero_or_one _).resolve_left
  intro hz
  have hm : Model A d {i} := by
    rintro w hw
    obtain rfl := mem_singleton.mp hw
    simp [loop,hz]
  simpa [hi] using h {i} hm

theorem pair_model {A : V → V → Bit} (loop : ∀ i, A i i = 0)
    {d : V → Bit} {u v : V} (hne : u ≠ v) (hu : A u v = d u) (hv : A v u = d v) :
    Model A d {u,v} := by
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · simp [hne,loop,hu]
  · obtain rfl := mem_singleton.mp hi
    simp [hne,loop,hv]

/-- A reciprocal pair and a one-way incoming neighbor already yield a
single probe that succeeds on all diagonals using supports of size at most two. -/
theorem fork_always_odd (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (hf : Fork A) : AlwaysOdd A := by
  classical
  obtain ⟨u,v,w,uv,vu,wu,uw⟩ := hf
  have neuv : u ≠ v := by rintro rfl; simp [loop] at uv
  have neuw : u ≠ w := by rintro rfl; simp [loop] at wu
  let a (i : V) : Bit := if i = v ∨ i = w then 1 else 0
  apply nonshield A a
  intro d h
  have dv := label_one loop h (i := v) (by simp [a])
  have dw := label_one loop h (i := w) (by simp [a])
  rcases bit_eq_zero_or_one (d u) with du | du
  · have hm := pair_model loop neuw (uw.trans du.symm) (wu.trans dw.symm)
    have z := h {u,w} hm
    rw [sum_insert (by simpa using neuw), sum_singleton] at z
    simp [a,neuv,neuw] at z
  · have hm := pair_model loop neuv (uv.trans du.symm) (vu.trans dv.symm)
    have z := h {u,v} hm
    rw [sum_insert (by simpa using neuv), sum_singleton] at z
    simp [a,neuv,neuw] at z

/-- In a minimal nonempty sinkless finite set, every target has a
predecessor for which it is the only possible successor. -/
private theorem trim_sinkless (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (hc : BareCycle A) :
    ∃ s : Finset V, s.Nonempty ∧ (∀ i ∈ s, ¬ Paired A i) ∧
      ∀ j ∈ s, ∃ i ∈ s, A i j = 1 ∧ ∀ k ∈ s, k ≠ j → A i k = 0 := by
  classical
  let P (n : ℕ) := ∃ s : Finset V, s.Nonempty ∧ (∀ i ∈ s, ¬ Paired A i) ∧
    Sinkless A s ∧ s.card = n
  obtain ⟨t,ht,hb,hs⟩ := hc
  have ex : ∃ n, P n := ⟨_,t,ht,hb,hs,rfl⟩
  obtain ⟨s,hn,hb,hs,eq⟩ := Nat.find_spec ex
  refine ⟨s,hn,hb,?_⟩
  intro j hj
  obtain ⟨v,hv,jv⟩ := hs j hj
  have vj : v ≠ j := by rintro rfl; simp [loop] at jv
  have no : ¬ Sinkless A (s.erase j) := by
    intro smaller
    have low := Nat.find_min' ex (show P (s.erase j).card from
      ⟨_, ⟨v, mem_erase.mpr ⟨vj,hv⟩⟩, fun i hi => hb i (mem_of_mem_erase hi), smaller,rfl⟩)
    exact (Nat.not_lt_of_ge (eq ▸ low : s.card ≤ (s.erase j).card)) (card_erase_lt_of_mem hj)
  unfold Sinkless at no
  push Not at no
  obtain ⟨i,hi,all⟩ := no
  have his := mem_of_mem_erase hi
  obtain ⟨w,hw,iw⟩ := hs i his
  have eqw : w = j := by
    by_contra h
    exact all w (mem_erase.mpr ⟨h,hw⟩) iw
  exact ⟨i,his,eqw ▸ iw,fun k hk hkj =>
    (bit_eq_zero_or_one _).resolve_right (all k (mem_erase.mpr ⟨hkj,hk⟩))⟩

/-- Extract a support on unpaired vertices whose induced outgoing degree
is one modulo two everywhere and whose every vertex has a predecessor. -/
theorem regular_cycle (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (hc : BareCycle A) : ∃ s : Finset V, s.Nonempty ∧ (∀ i ∈ s, ¬ Paired A i) ∧
      (∀ j ∈ s, ∃ i ∈ s, A i j = 1) ∧ (∀ i ∈ s, (∑ j ∈ s, A i j) = 1) := by
  classical
  obtain ⟨s,hn,bare,pred⟩ := trim_sinkless A loop hc
  have pick (j : s) : ∃ i : s, A i j = 1 ∧ ∀ k ∈ s, k ≠ j.val → A i k = 0 := by
    obtain ⟨i,hi,ij,more⟩ := pred j j.property
    exact ⟨⟨i,hi⟩,ij,more⟩
  choose p hp using pick
  have inj : Function.Injective p := by
    intro j k he
    by_contra ne
    have z := (hp k).2 j j.property (fun h => ne (Subtype.ext h))
    rw [← he, (hp j).1] at z
    exact one_ne_zero z
  have reg (i : V) (hi : i ∈ s) : (∑ j ∈ s, A i j) = 1 := by
    obtain ⟨j,hj⟩ := (Finite.surjective_of_injective inj) ⟨i,hi⟩
    have he := congrArg Subtype.val hj
    have yes := (hp j).1
    have no := (hp j).2
    rw [he] at yes no
    rw [sum_eq_single j.val (fun k hk ne => no k hk ne) (by simp)]
    exact yes
  refine ⟨s,hn,bare,?_,reg⟩
  intro j hj
  obtain ⟨i,hi,ij,_⟩ := pred j hj
  exact ⟨i,hi,ij⟩

/-- A directed cycle in the unpaired part supplies a probe that survives
every diagonal labeling. -/
theorem cycle_always_odd (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (hc : BareCycle A) : AlwaysOdd A := by
  classical
  obtain ⟨s,hn,bare,pred,reg⟩ := regular_cycle A loop hc
  obtain ⟨u,hu⟩ := hn
  let k : Bit := ∑ _w ∈ s.erase u, (1 : Bit)
  let a (i : V) : Bit := if i = u then 1 + k else 1
  have odds : (∑ i ∈ s, a i) = 1 := by
    rw [← add_sum_erase s a hu]
    have eq : (∑ w ∈ s.erase u, a w) = k :=
      sum_congr rfl fun w hw => by simp [a,ne_of_mem_erase hw]
    simp [eq,a,add_assoc,CharTwo.add_self_eq_zero]
  apply nonshield A a
  intro d inv
  have others (i : V) (hi : i ≠ u) : d i = 1 := label_one loop inv (by simp [a,hi])
  by_cases du : d u = 1
  · have hm : Model A d s := by
      intro i hi
      by_cases e : i = u
      · subst i; exact (reg u hi).trans du.symm
      · exact (reg i hi).trans (others i e).symm
    exact zero_ne_one ((inv s hm).symm.trans odds)
  · have uz := (bit_eq_zero_or_one _).resolve_right du
    have au := (bit_eq_zero_or_one (a u)).resolve_right (fun e => du (label_one loop inv e))
    obtain ⟨v,hv,vu⟩ := pred u hu
    have ne : v ≠ u := by rintro rfl; simp [loop] at vu
    have uv := (bit_eq_zero_or_one (A u v)).resolve_right (fun e => bare u hu ⟨v,e,vu⟩)
    have hm := pair_model loop ne (vu.trans (others v ne).symm) (uv.trans uz.symm)
    have z := inv {v,u} hm
    rw [sum_insert (by simpa using ne), sum_singleton, au] at z
    simp [a,ne] at z

/-- An exact classification of the existence of an odd probe valid for
every diagonal labeling of a fixed loopless binary digraph. -/
theorem always_odd_iff (A : V → V → Bit) (loop : ∀ i, A i i = 0) :
    AlwaysOdd A ↔ Fork A ∨ BareCycle A := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    by_contra! hn
    obtain ⟨d,hd⟩ := shielding A loop hn.1 hn.2 a
    obtain ⟨s,hs,odd⟩ := ha d
    exact zero_ne_one ((hd s hs).symm.trans odd)
  · rintro (hf | hc)
    · exact fork_always_odd A loop hf
    · exact cycle_always_odd A loop hc

/-- On a finite strongly connected graph a probe survives every labeling
exactly when some arc is one-way. -/
theorem strongly_connected_iff [Fintype V] (A : V → V → Bit) (loop : ∀ i, A i i = 0)
    (reach : ∀ u v, Relation.ReflTransGen (fun i j => A i j = 1) u v) :
    AlwaysOdd A ↔ ∃ u v, A u v = 1 ∧ A v u = 0 := by
  classical
  rw [always_odd_iff A loop]
  constructor
  · rintro (⟨u,v,w,_,_,wu,uw⟩ | ⟨s, ⟨i, hi⟩, bare, hs⟩)
    · exact ⟨w,u,wu,uw⟩
    · obtain ⟨j,_,ij⟩ := hs i hi
      exact ⟨i,j,ij,(bit_eq_zero_or_one _).resolve_right (fun ji => bare i hi ⟨j,ij,ji⟩)⟩
  · rintro ⟨u,v,uv,vu⟩
    by_cases f : Fork A
    · exact Or.inl f
    have before {i j : V} (e : A i j = 1) (p : Paired A j) : Paired A i := by
      obtain ⟨k,jk,kj⟩ := p
      exact ⟨j,e,(bit_eq_zero_or_one _).resolve_left (fun h => f ⟨j,k,i,jk,kj,e,h⟩)⟩
    have back {i j : V} (r : Relation.ReflTransGen (fun k l => A k l = 1) i j) :
        Paired A j → Paired A i := by
      induction r with
      | refl => exact id
      | tail _ e ih => exact fun h => ih (before e h)
    have vbare : ¬ Paired A v := fun ⟨j,vj,jv⟩ => f ⟨v,j,u,vj,jv,uv,vu⟩
    have ne : v ≠ u := by rintro rfl; simp [loop] at uv
    refine Or.inr ⟨univ, ⟨v,mem_univ v⟩, fun i _ p => vbare (back (reach v i) p), ?_⟩
    intro i _
    have different : ∃ j : V, i ≠ j := by
      by_cases e : i = v
      · exact ⟨u,e ▸ ne⟩
      · exact ⟨v,e⟩
    obtain ⟨j,ne⟩ := different
    obtain ⟨k,ik,_⟩ := ((reach i j).cases_head).resolve_left ne
    exact ⟨k,mem_univ _,ik⟩

end Rigidity
