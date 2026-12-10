import TailCover

namespace SpinGram

/-- A pair of complementary ternary clauses depends only on the square
of its signed literal sum. -/
theorem nae_square {a b c : ℤ} (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    ¬ (a = b ∧ b = c) ↔ (a+b+c)^2 = 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;> decide

/-- Incidence vectors telescope on the path in the fixed host, even when
the first and third vertices or the second and fourth vertices coincide. -/
theorem path_sum {V : Type*} [AddCommGroup V] (a b c d : V) :
    (b-a)+(c-b)+(d-c) = d-a := by abel

/-- The differences of four antipodal-pair masses are determined by total
mass and the three pair correlations. No fourth-order consistency assumption
is used to compare two restrictions to three spins. -/
theorem three_spin_overlap (a b c d : ℚ)
    (total : a+b+c+d=0) (p : a+b-c-d=0) (q : a-b+c-d=0) (r : a-b-c+d=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- With no directed three-edge walk, the presence of one- and two-edge
incoming walks recovers a proper three-colouring. Triangle-freeness of the
underlying graph makes every three-edge directed walk a path. -/
theorem colour_of_no_walk {V : Type*} (E : V → V → Prop)
    (no3 : ∀ a b c d, E a b → E b c → E c d → False) :
    ∃ h : V → ℕ, (∀ v, h v ≤ 2) ∧ ∀ u v, E u v → h u < h v := by
  classical
  let one := fun v => ∃ u, E u v
  let two := fun v => ∃ a b, E a b ∧ E b v
  let h := fun v => if two v then 2 else if one v then 1 else 0
  refine ⟨h, ?_, ?_⟩
  · intro v
    simp only [h]
    split <;> simp_all
    split <;> decide
  · intro u v edge
    have n : ¬ two u := by
      rintro ⟨a,b,ab,bu⟩
      exact no3 a b u v ab bu edge
    have ov : one v := ⟨u,edge⟩
    by_cases ou : one u
    · obtain ⟨w,wu⟩ := ou
      have tv : two v := ⟨w,u,wu,edge⟩
      simp [h,n,tv,show one u from ⟨w,wu⟩]
    · by_cases tv : two v <;> simp [h,n,ou,tv,ov]

/-- Mycielski recolouring on one old edge, with the apex colour forbidden
at both clone vertices. -/
private theorem recolour_edge {C : Type*} [DecidableEq C] (u v a b k : C)
    (uv : u ≠ v) (av : a ≠ v) (ub : u ≠ b) :
    (if u=k then a else u) ≠ (if v=k then b else v) := by
  by_cases hu : u=k <;> by_cases hv : v=k <;> simp_all

private theorem odd_five : ∀ k a b c d e : Fin 3,
    a≠k → b≠k → c≠k → d≠k → e≠k → a≠b → b≠c → c≠d → d≠e → e≠a → False := by
  intro k a b c d e h1 h2 h3 h4 h5 ab bc cd de ea
  have pair (x y z : Fin 3) (hx : x≠k) (hy : y≠k) (hz : z≠k) (xy : x≠y) (yz : y≠z) :
      x=z := by omega
  exact ea ((pair c d e h3 h4 h5 cd de).symm.trans (pair a b c h1 h2 h3 ab bc).symm)

/-- The fixed 11-vertex host has no proper three-colouring. -/
theorem host_obstruction (base clone : Fin 5 → Fin 3) (apex : Fin 3)
    (cl : ∀ i, clone i ≠ apex)
    (edges : ∀ i, base i ≠ base (i+1) ∧ clone i ≠ base (i+1) ∧ base i ≠ clone (i+1)) :
    False := by
  let f := fun i => if base i = apex then clone i else base i
  have off (i : Fin 5) : f i ≠ apex := by
    by_cases hi : base i = apex <;> simp [f,hi,cl]
  have adj (i : Fin 5) : f i ≠ f (i+1) :=
    recolour_edge _ _ _ _ _ (edges i).1 (edges i).2.1 (edges i).2.2
  exact odd_five apex (f 0) (f 1) (f 2) (f 3) (f 4)
    (off _) (off _) (off _) (off _) (off _) (adj 0) (adj 1) (adj 2) (adj 3) (adj 4)

/-- Deleting a necessary NAE triple from an inconsistent template forces
its signed ports equal on every remaining model. -/
theorem deleted_ports {X C : Type*} (Q : X → Prop) (a b c : X → C)
    (bad : ¬ ∃ x, Q x ∧ ¬ (a x = b x ∧ b x = c x)) :
    ∀ x, Q x → a x = b x ∧ b x = c x := by
  classical
  intro x hx
  by_contra h
  exact bad ⟨x,hx,h⟩

/-- A matrix of scalar products of finite features is positive on every
quadratic test vector. Applies to signed unit basis vectors on cut classes
and to their Walsh-linear images. -/
theorem finite_gram_positive {I J : Type*} (rows : Finset I) (cols : Finset J)
    (p : I → ℚ) (v : I → J → ℚ) :
    0 ≤ ∑ i ∈ rows, ∑ j ∈ rows, ∑ a ∈ cols, (p i * v i a) * (p j * v j a) := by
  have eq : (∑ i ∈ rows, ∑ j ∈ rows, ∑ a ∈ cols, (p i * v i a) * (p j * v j a))
      = ∑ a ∈ cols, (∑ i ∈ rows, p i * v i a)^2 := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ i ∈ rows, ∑ a ∈ cols, ∑ j ∈ rows, (p i * v i a) * (p j * v j a) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Rank threshold algebra. On the Walsh cube of one support, translating a
zero column relation preserves its squared norm. If one column lies outside
the span of all the others, translating the relation to that column forces
every coefficient to vanish. -/
theorem independent_cube {G V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup V] [Module ℚ V] (vec : G → V) (lower : Submodule ℚ V)
    (top : G) (outside : vec top ∉ lower) (other : ∀ g, g ≠ top → vec g ∈ lower)
    (c : G → ℚ) (translated : ∀ a, ∑ g, c g • vec (g+a) = 0) :
    ∀ g, c g = 0 := by
  classical
  intro g
  let a := top-g
  have ht : g+a = top := by dsimp [a]; abel
  have rest : ∑ j ∈ Finset.univ.erase g, c j • vec (j+a) ∈ lower := by
    apply Submodule.sum_mem
    intro j hj
    apply lower.smul_mem
    apply other
    intro same
    exact (Finset.mem_erase.mp hj).1 (add_right_cancel (same.trans ht.symm))
  have eq := Finset.sum_erase_add Finset.univ (fun j => c j • vec (j+a)) (Finset.mem_univ g)
  rw [translated, ht] at eq
  have inside : c g • vec top ∈ lower := by
    rw [eq_neg_of_add_eq_zero_right eq]
    exact lower.neg_mem rest
  by_contra nz
  have scaled := lower.smul_mem (c g)⁻¹ inside
  exact outside (by simpa [smul_smul,nz] using scaled)

/-- A new top column in a translation-invariant definite Gram realization
requires at least as many dimensions as the entire index group. For the
Walsh characters on a d-element support the group has cardinality 2^d. -/
theorem cube_rank_bound {G V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (definite : ∀ x, B x x = 0 → x = 0)
    (vec : G → V) (inv : ∀ i j a, B (vec (i+a)) (vec (j+a)) = B (vec i) (vec j))
    (lower : Submodule ℚ V) (top : G) (outside : vec top ∉ lower)
    (other : ∀ g, g ≠ top → vec g ∈ lower) :
    Fintype.card G ≤ Module.finrank ℚ V := by
  have li : LinearIndependent ℚ vec := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel
    apply independent_cube vec lower top outside other c
    intro a
    apply definite
    have expand (f : G → V) : B (∑ i, c i • f i) (∑ j, c j • f j) =
        ∑ i, ∑ j, c i * (c j * B (f j) (f i)) := by
      simp [map_sum, LinearMap.sum_apply, Finset.mul_sum, smul_eq_mul]
    rw [expand (fun i => vec (i+a))]
    simp_rw [inv]
    rw [← expand vec, rel]
    simp
  exact li.fintype_card_le_finrank

end SpinGram
