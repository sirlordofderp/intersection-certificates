import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace PrincipalParity
variable {I : Type*}

/-- Connectivity formulated as a crossing condition on every nontrivial cut. -/
def Conn (R : I → I → Prop) (s : Set I) : Prop :=
  ∀ A : I → Prop, (∃ i ∈ s, A i) → (∃ j ∈ s, ¬ A j) →
    ∃ i ∈ s, ∃ j ∈ s, A i ∧ ¬ A j ∧ R i j

def Path4 (R B : I → I → Prop) : Prop :=
  ∃ i j k l, R i j ∧ R j k ∧ R k l ∧ B i k ∧ B i l ∧ B j l

structure Colors (R B : I → I → Prop) : Prop where
  rs : ∀ {i j}, R i j → R j i
  bs : ∀ {i j}, B i j → B j i
  apart : ∀ {i j}, R i j → ¬ B i j
  noTri : ∀ {i j k}, R i j → B j k → R i k ∨ B i k

variable {R B : I → I → Prop}

private lemma flipColors (h : Colors R B) : Colors B R where
  rs := h.bs
  bs := h.rs
  apart := fun b r => h.apart r b
  noTri b r := (h.noTri (h.rs r) (h.bs b)).symm.imp h.bs h.rs

private lemma flipPath (h : Colors R B) (p : Path4 B R) : Path4 R B := by
  obtain ⟨a,b,c,d,ab,bc,cd,ac,ad,bd⟩ := p
  exact ⟨c,a,d,b,h.rs ac,ad,h.rs bd,cd,h.bs bc,ab⟩

private lemma afterDeletion {s : Set I} {v : I} (h : Colors R B)
    (rc : Conn R s) (bc : Conn B s) (hv : v ∈ s)
    (hne : ∃ i ∈ s, i ≠ v) (disc : ¬ Conn R (s \ {v})) : Path4 R B := by
  classical
  unfold Conn at disc
  push Not at disc
  obtain ⟨A,⟨a,ha,aa⟩,⟨b,hb,bb⟩,sep⟩ := disc
  obtain ⟨v',_,w,hw,eq,wv,bvw⟩ := bc (· = v) ⟨v,hv,rfl⟩ hne
  subst v'
  let side := fun i => i ≠ v ∧ (A i ↔ A w)
  have away : ∃ i ∈ s, i ≠ v ∧ ¬ side i := by
    by_cases e : A w
    · exact ⟨b,hb.1,hb.2,fun hs => bb (hs.2.mpr e)⟩
    exact ⟨a,ha.1,ha.2,fun hs => e (hs.2.mp aa)⟩
  have same {i j} (hi : i ∈ s) (hj : j ∈ s) (si : side i) (jv : j ≠ v) (rij : R i j) :
      side j := by
    refine ⟨jv, Iff.trans ?_ si.2⟩
    exact ⟨fun aj => Classical.byContradiction fun na => sep j ⟨hj,jv⟩ i ⟨hi,si.1⟩ aj na (h.rs rij),
      fun ai => Classical.byContradiction fun na => sep i ⟨hi,si.1⟩ j ⟨hj,jv⟩ ai na rij⟩
  obtain ⟨l,hl,z,hz,⟨lv,out⟩,nz,rlz⟩ := rc _ away ⟨v,hv,fun e => e.1 rfl⟩
  have zv : z = v := by
    by_contra ne
    exact out (same hz hl (Classical.byContradiction fun no => nz ⟨ne,no⟩) lv (h.rs rlz))
  subst z
  have sw : side w := ⟨wv,Iff.rfl⟩
  have bwl := h.bs ((h.noTri rlz bvw).resolve_left
    (fun rlw => out (same hw hl sw lv (h.rs rlw))))
  let pick := fun i => side i ∧ B i v ∧ B i l
  obtain ⟨i,hi,j,hj,⟨si,biv,bil⟩,nj,rij⟩ :=
    rc pick ⟨w,hw,sw,h.bs bvw,bwl⟩ ⟨v,hv,fun e => e.1.1 rfl⟩
  have jv : j ≠ v := by
    rintro rfl
    exact h.apart rij biv
  have sj := same hi hj si jv rij
  have bjl := (h.noTri (h.rs rij) bil).resolve_left (fun r => out (same hj hl sj lv r))
  have rjv := (h.noTri (h.rs rij) biv).resolve_right (fun b => nj ⟨sj,b,bjl⟩)
  exact ⟨i,j,v,l,rij,rjv,h.rs rlz,biv,bil,bjl⟩

/-- Two disjoint connected colors without a rainbow triangle force the
complementary induced paths on the same four vertices. -/
theorem two_colors (h : Colors R B) (s : Set I) (finite : s.Finite)
    (rc : Conn R s) (bc : Conn B s) (size : ∃ i ∈ s, ∃ j ∈ s, i ≠ j) :
    Path4 R B := by
  classical
  induction s, finite using Set.Finite.induction_on with
  | empty => simp at size
  | @insert v s hv _ ih =>
    have nonempty : s.Nonempty := by
      by_contra no
      rw [Set.not_nonempty_iff_eq_empty.mp no] at size
      simp at size
    obtain ⟨w,hw⟩ := nonempty
    have ne : w ≠ v := by rintro rfl; exact hv hw
    have more : ∃ i ∈ insert v s, i ≠ v := ⟨w,Set.mem_insert_of_mem _ hw,ne⟩
    have del : (insert v s : Set I) \ {v} = s := by ext i; simp; grind
    by_cases small : ∃ i ∈ s, ∃ j ∈ s, i ≠ j
    · by_cases r : Conn R s
      · by_cases b : Conn B s
        · exact ih r b small
        exact flipPath h (afterDeletion (flipColors h) bc rc (Set.mem_insert _ _) more (by rw [del]; exact b))
      exact afterDeletion h rc bc (Set.mem_insert _ _) more (by rw [del]; exact r)
    · have only : ∀ i ∈ s, w = i := fun i hi => Classical.byContradiction fun d => small ⟨w,hw,i,hi,d⟩
      obtain ⟨x,_,y,hy,rfl,dy,r⟩ := rc (· = v) ⟨v,Set.mem_insert _ _,rfl⟩ more
      obtain ⟨z,_,t,ht,rfl,dt,b⟩ := bc (· = x) ⟨x,Set.mem_insert _ _,rfl⟩
        ⟨y,hy,dy⟩
      rw [← only y ((Set.mem_insert_iff.mp hy).resolve_left dy)] at r
      rw [← only t ((Set.mem_insert_iff.mp ht).resolve_left dt)] at b
      exact False.elim (h.apart r b)

section Calculus

variable {K : Type*} [Field K]

/-- The normalized inverse and its logarithmic label. The d functions
stand for coordinate derivatives divided by the common pivot factor.
All differential identities used below are explicit hypotheses. -/
structure Table (I K : Type*) [Field K] where
  k : I → I → K
  label : K → K
  d : I → K → K
  nz : ∀ i j, k i j ≠ 0
  sym : ∀ i j, label (k i j) = label (k j i)
  apart : ∀ i j, (k i j - k j i) * label (k i j) = 0
  dk : ∀ i j t, i ≠ t → j ≠ t →
    d t (k i j) = (k i t - k i j) * (k t j - k i j) - k i j ^ 2
  dg : ∀ i j t, i ≠ t → j ≠ t →
    label (k i j) = 0 → label (k t j) = 0 →
    d t (label (k i j)) * k i j = label (k i t) * k i t * (k t j - k i j)
  dg' : ∀ i j t, i ≠ t → j ≠ t →
    label (k i j) = 0 → label (k i t) = 0 →
    d t (label (k i j)) * k i j = label (k t j) * k t j * (k i t - k i j)
  dz : ∀ t, d t 0 = 0

variable (T : Table I K)

def Red (i j : I) := T.k i j ≠ T.k j i
def Blue (i j : I) := i ≠ j ∧ T.label (T.k i j) ≠ 0

private lemma redOff {i j} (h : Red T i j) : i ≠ j := by
  rintro rfl
  exact h rfl

private lemma apartColor {i j} (h : Red T i j) : ¬ Blue T i j := by
  exact fun b => (mul_ne_zero (sub_ne_zero.mpr h) b.2) (T.apart i j)

private lemma blueSym {i j} (h : Blue T i j) : Blue T j i :=
  ⟨h.1.symm, by rw [T.sym]; exact h.2⟩

private lemma blueRow {i j l} (h : Blue T i j) (hi : ¬ Blue T i l) (hj : ¬ Blue T j l) :
    T.k i l = T.k j l := by
  have li : i ≠ l := by rintro rfl; exact hj (blueSym T h)
  have lj : j ≠ l := by rintro rfl; exact hi h
  have zi : T.label (T.k i l) = 0 := Classical.byContradiction fun e => hi ⟨li,e⟩
  have zj : T.label (T.k j l) = 0 := Classical.byContradiction fun e => hj ⟨lj,e⟩
  have step := T.dg i l j h.1 lj.symm zi zj
  rw [zi, T.dz, zero_mul] at step
  exact (sub_eq_zero.mp ((mul_eq_zero.mp step.symm).resolve_left
    (mul_ne_zero h.2 (T.nz i j)))).symm

/-- A red edge has identical outward and inward entries to any vertex
with neither incident edge red. -/
theorem red_twins {i j l} (h : Red T i j) (hi : ¬ Red T i l) (hj : ¬ Red T j l) :
    T.k i l = T.k j l ∧ T.k l i = T.k l j := by
  have lj : l ≠ j := by rintro rfl; exact hi h
  have ei : T.k i l = T.k l i := not_ne_iff.mp hi
  have ej : T.k j l = T.k l j := not_ne_iff.mp hj
  have step := congrArg (T.d j) ei
  rw [T.dk i l j (redOff T h) lj, T.dk l i j lj (redOff T h), ← ei, ← ej] at step
  have eq : (T.k i j - T.k j i) * (T.k j l - T.k i l) = 0 := by
    calc
      _ = ((T.k i j - T.k i l) * (T.k j l - T.k i l) - T.k i l ^ 2) -
          ((T.k j l - T.k i l) * (T.k j i - T.k i l) - T.k i l ^ 2) := by ring
      _ = 0 := sub_eq_zero.mpr step
  have a := (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h))).symm
  exact ⟨a, ei.symm.trans (a.trans ej)⟩

/-- The same conclusion for a blue edge, including the transpose
direction obtained by interchanging the labels in the derivative. -/
theorem blue_twins {i j l} (h : Blue T i j) (hi : ¬ Blue T i l) (hj : ¬ Blue T j l) :
    T.k i l = T.k j l ∧ T.k l i = T.k l j := by
  have out := blueRow T h hi hj
  have li : i ≠ l := by rintro rfl; exact hj (blueSym T h)
  have lj : j ≠ l := by rintro rfl; exact hi h
  have zi : T.label (T.k i l) = 0 := Classical.byContradiction fun e => hi ⟨li,e⟩
  have zj : T.label (T.k j l) = 0 := Classical.byContradiction fun e => hj ⟨lj,e⟩
  have step := T.dg' l i j lj.symm h.1 (by rw [T.sym]; exact zi)
    (by rw [T.sym]; exact zj)
  rw [T.sym l i, zi, T.dz, zero_mul] at step
  exact ⟨out, (sub_eq_zero.mp ((mul_eq_zero.mp step.symm).resolve_left
    (mul_ne_zero (blueSym T h).2 (T.nz j i)))).symm⟩

private lemma colors : Colors (Red T) (Blue T) where
  rs := fun r => Ne.symm r
  bs := blueSym T
  apart := apartColor T
  noTri := by
    intro i j k red blue
    by_cases r : Red T i k
    · exact Or.inl r
    have e := (red_twins T red r (fun g => apartColor T g blue)).1
    exact Or.inr ⟨fun h => by subst k; exact apartColor T red (blueSym T blue),
      by rw [e]; exact blue.2⟩

/-- A complementary path pair would force the two orientations of
its first red edge to coincide. -/
theorem no_paths : ¬ Path4 (Red T) (Blue T) := by
  rintro ⟨i,j,k,l,ij,jk,kl,ik,il,jl⟩
  obtain ⟨a,b⟩ := blue_twins T ik (apartColor T ij)
    (apartColor T ((colors T).rs jk))
  obtain ⟨c,d⟩ := blue_twins T jl (apartColor T jk)
    (apartColor T ((colors T).rs kl))
  obtain ⟨e,f⟩ := red_twins T ij (fun t => apartColor T t il)
    (fun t => apartColor T t jl)
  have u : T.k j l = T.k l i := by
    have z : T.k j l = T.k l j := Classical.byContradiction fun t => apartColor T t jl
    exact z.trans f.symm
  have hin := congrArg (T.d l) a
  have hout := congrArg (T.d l) b
  have nkl := redOff T kl
  rw [T.dk i j l il.1 jl.1, T.dk k j l nkl jl.1, ← a, ← d, ← a, e] at hin
  rw [T.dk j i l jl.1 il.1, T.dk j k l jl.1 nkl, ← b, ← c, ← b, ← u] at hout
  have eq1 : T.k j l = T.k i j := by
    have zero := sub_left_inj.mp hin
    rw [sub_self, zero_mul, ← f, ← u] at zero
    exact sub_eq_zero.mp (mul_self_eq_zero.mp zero)
  have eq2 : T.k j l = T.k j i := by
    have zero := sub_left_inj.mp hout
    rw [sub_self, mul_zero] at zero
    exact sub_eq_zero.mp (mul_self_eq_zero.mp zero)
  exact ij (eq1.symm.trans eq2)

/-- The two normalized graphs cannot both be connected. -/
theorem incompatible (s : Set I) (finite : s.Finite)
    (size : ∃ i ∈ s, ∃ j ∈ s, i ≠ j) (red : Conn (Red T) s) (blue : Conn (Blue T) s) :
    False :=
  no_paths T (two_colors (colors T) s finite red blue size)

/-- In a table without a nontrivial block of equal external rows and
columns, any edge of a color forces that color to be connected. -/
def PrimeTable : Prop :=
  ∀ A : I → Prop, (∃ i j, A i ∧ A j ∧ i ≠ j) → (∃ k, ¬ A k) →
    (∀ i j l, A i → A j → ¬ A l → T.k i l = T.k j l ∧ T.k l i = T.k l j) → False

private lemma connects (prime : PrimeTable T) (E : I → I → Prop)
    (sym : ∀ {i j}, E i j → E j i)
    (twins : ∀ {i j l}, E i j → ¬ E i l → ¬ E j l →
      T.k i l = T.k j l ∧ T.k l i = T.k l j)
    {a b : I} (edge : E a b) (ne : a ≠ b) : Conn E Set.univ := by
  classical
  let Closed := fun A : I → Prop => ∀ i j, A i → E i j → A j
  let C := fun i => ∀ A : I → Prop, Closed A → A a → A i
  have ca : C a := fun _ _ h => h
  have closed : Closed C := fun i j ci e A h ha => h i j (ci A h ha) e
  have total (v : I) : C v := by
    by_contra nv
    apply prime C ⟨a,b,ca,closed a b ca edge,ne⟩ ⟨v,nv⟩
    intro i j l ci cj nl
    let D := fun t => C t ∧ T.k a l = T.k t l ∧ T.k l a = T.k l t
    have cd : Closed D := by
      rintro p q ⟨cp,hp,gp⟩ e
      have cq := closed p q cp e
      obtain ⟨eq,rev⟩ := twins e (fun h => nl (closed p l cp h)) (fun h => nl (closed q l cq h))
      exact ⟨cq,hp.trans eq,gp.trans rev⟩
    have di := ci D cd ⟨ca,rfl,rfl⟩
    have dj := cj D cd ⟨ca,rfl,rfl⟩
    exact ⟨di.2.1.symm.trans dj.2.1, di.2.2.symm.trans dj.2.2⟩
  rintro A ⟨i,_,ai⟩ ⟨j,_,nj⟩
  by_contra! miss
  by_cases h : A a
  · exact nj (total j A (fun p q ap epq => Classical.byContradiction fun nq =>
      miss p (Set.mem_univ _) q (Set.mem_univ _) ap nq epq) h)
  · exact total i (fun z => ¬ A z) (fun p q np epq aq =>
      miss q (Set.mem_univ _) p (Set.mem_univ _) aq np (sym epq)) h ai

/-- Structural dichotomy for every finite prime normalized table. -/
theorem prime_dichotomy [Finite I] (prime : PrimeTable T) :
    (∀ i j, T.k i j = T.k j i) ∨ (∀ i j, i ≠ j → T.label (T.k i j) = 0) := by
  by_contra! bad
  obtain ⟨⟨a,b,red⟩,⟨i,j,ne,blue⟩⟩ := bad
  have ab := redOff T red
  exact incompatible T Set.univ (Set.finite_univ)
    ⟨a,Set.mem_univ _,b,Set.mem_univ _,ab⟩
    (connects T prime (Red T) (colors T).rs (red_twins T) red ab)
    (connects T prime (Blue T) (colors T).bs (blue_twins T) ⟨ne,blue⟩ ne)

end Calculus

section Lift

/-- A label on vertices whose value at the tail of each arc is the
difference of a potential across the arc. -/
def Tail {R : Type*} [Sub R] (arc : I → I → Prop) (x : I → R) : Prop :=
  ∃ h : I → R, ∀ i j, arc i j → x i = h i - h j

/-- An integral lift of a binary tail potential can be removed *before*
division by two. All out-neighbors have identical potential, so there is
still just one label per vertex. -/
theorem split_tail (arc : I → I → Prop) (out : ∀ i, ∃ j, arc i j)
    (a : I → ℤ) (h : Tail arc (fun i => (a i : ZMod 2))) :
    ∃ z d : I → ℤ, Tail arc z ∧ a = z + (2 : ℤ) • d := by
  classical
  choose nextv edge using out
  obtain ⟨p, pot⟩ := h
  let z := fun i => (↑(p i).val : ℤ) - ↑(p (nextv i)).val
  have tz : Tail arc z := by
    refine ⟨fun i => ↑(p i).val, ?_⟩
    intro i j e
    have same := sub_right_inj.mp ((pot i (nextv i) (edge i)).symm.trans (pot i j e))
    simp [z, same]
  have dvd (i : I) : (2 : ℤ) ∣ a i - z i := by
    have hh : ((a i - z i : ℤ) : ZMod 2) = 0 := by
      simp [z, pot i (nextv i) (edge i)]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hh
  choose d hd using dvd
  refine ⟨z, d, tz, ?_⟩
  funext i
  change a i = z i + 2 * d i
  rw [← hd i]
  ring

/-- Each functional sums labels on one set or cycle. If parity invariants
of F are tail potentials, and potentials telescope on both families, all
power-of-two congruences on F hold on every cycle in C. -/
theorem lift_congruences (arc : I → I → Prop) (out : ∀ i, ∃ j, arc i j)
    (F C : Set ((I → ℤ) →ₗ[ℤ] ℤ))
    (binary : ∀ a : I → ℤ, (∀ f ∈ F, (2 : ℤ) ∣ f a) →
      Tail arc (fun i => (a i : ZMod 2)))
    (tel : ∀ z : I → ℤ, Tail arc z → ∀ f ∈ F ∪ C, f z = 0)
    (k : ℕ) (a : I → ℤ) (inv : ∀ f ∈ F, (2 : ℤ)^k ∣ f a) :
    ∀ f ∈ C, (2 : ℤ)^k ∣ f a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have ev : ∀ f ∈ F, (2 : ℤ) ∣ f a := by
      intro f hf
      apply dvd_trans _ (inv f hf)
      rw [pow_succ']
      exact dvd_mul_right _ _
    obtain ⟨z,d,tz,eq⟩ := split_tail arc out a (binary a ev)
    have twice (f) (hf : f ∈ F ∪ C) : f a = 2 * f d := by
      rw [eq, map_add, map_smul, tel z tz f hf, zero_add]
      rfl
    have reduced : ∀ f ∈ F, (2 : ℤ)^k ∣ f d := by
      intro f hf
      have h := inv f hf
      rw [pow_succ', twice f (Or.inl hf)] at h
      exact Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) h
    intro f hf
    rw [twice f (Or.inr hf), pow_succ']
    exact mul_dvd_mul_left _ (ih d reduced f hf)

end Lift

section Pin
abbrev Bit := ZMod 2
variable {J : Type*}

/-- On a pinned affine section, collect the varying first coordinates
and use the partner on all remaining positions. -/
noncomputable def pack (X Y : J → (J → Bit) →ₗ[Bit] Bit) (t : J → Bit) : J → Bit := by
  classical
  exact fun i => if X i = 0 then Y i t else X i t

/-- No hidden correlations among the varying first coordinates are
possible. The only extra terms allowed by the hypothesis involve X alone. -/
theorem pack_surjective [Fintype J] (X Y : J → (J → Bit) →ₗ[Bit] Bit)
    (inj : ∀ t, (∀ i, X i t = 0) → (∀ i, Y i t = 0) → t = 0)
    (polar : ∀ t, (∀ j, X j t = 0) → ∀ i u, X i u * Y i t = 0) :
    Function.Surjective (pack X Y) := by
  classical
  apply Finite.surjective_of_injective
  intro t u eq
  have hx (i : J) : X i (t-u) = 0 := by
    by_cases h : X i = 0
    · simp [h]
    rw [map_sub, sub_eq_zero]
    simpa [pack,h] using congrFun eq i
  apply sub_eq_zero.mp
  apply inj _ hx
  intro i
  by_cases h : X i = 0
  · rw [map_sub, sub_eq_zero]
    simpa [pack,h] using congrFun eq i
  by_contra ne
  apply h
  apply LinearMap.ext
  intro v
  exact (mul_eq_zero.mp (polar _ hx i v)).resolve_right ne

/-- A separate conflict row excludes simultaneous variation of its two
endpoints, even when the section mixes arbitrary output coordinates. -/
theorem conflict (X Y : J → (J → Bit) →ₗ[Bit] Bit)
    (onto : Function.Surjective (pack X Y)) (i j s : J)
    (ij : i ≠ j) (si : s ≠ i) (sj : s ≠ j)
    (row : ∀ t u, X s t * Y s u + X s u * Y s t =
      X i t * X j u + X i u * X j t) : X i = 0 ∨ X j = 0 := by
  classical
  by_contra! both
  obtain ⟨t,ht⟩ := onto (fun k => if k = i then 1 else 0)
  obtain ⟨u,hu⟩ := onto (fun k => if k = j then 1 else 0)
  have it : X i t = 1 := by simpa [pack,both.1] using congrFun ht i
  have ju : X j u = 1 := by simpa [pack,both.2] using congrFun hu j
  have iu : X i u = 0 := by simpa [pack,both.1,ij] using congrFun hu i
  have st : X s t = 0 := by
    by_cases h : X s = 0
    · simp [h]
    simpa [pack,h,si] using congrFun ht s
  have su : X s u = 0 := by
    by_cases h : X s = 0
    · simp [h]
    simpa [pack,h,sj] using congrFun hu s
  simpa [st,su,it,ju,iu] using row t u

end Pin
end PrincipalParity
