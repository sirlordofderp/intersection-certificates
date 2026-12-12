import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WindingLift

/-- If an integral winding satisfies all cycle inequalities, its edge
potential gives a signed step and a proper color on this edge. -/
theorem edgeRecovery (p q w : ℤ) (forward : q ≤ p + 1 - 3*w)
    (backward : p ≤ q + 1 + 3*w) (odd : (3*w + q - p) % 2 = 1) :
    (3*w + q - p = 1 ∨ 3*w + q - p = -1) ∧ p % 3 ≠ q % 3 := by
  omega

/-- One forbidden residue at doubled precision removes exactly one bit value.
Here R is the set of allowed integers, t the old evaluation, z the increment. -/
theorem forcedBit (R : ℤ → Prop) (M t : ℤ)
    (period : ∀ a b : ℤ, R (a + 2*M*b) ↔ R a)
    (old : R t ∨ R (t+M)) (bad : ¬ R t) (z : ℤ) :
    R (t+M*z) ↔ z % 2 = 1 := by
  have h := period (t + M*(z%2)) (z/2)
  have eq : t + M*(z%2) + 2*M*(z/2) = t+M*z := by
    have e : z%2 + 2*(z/2) = z := by omega
    linear_combination M * e
  rw [eq] at h
  rw [h]
  rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with e|e
  · simp [e, bad]
  · simp [e, old.resolve_left bad]

/-- Summing forced rows with even coefficient sum 2d. The new sibling
has d-evaluation changed by M*b. An extra bit changes it by M*z.
A discrepancy of M modulo 2M persists, so no such child works. -/
theorem excludeSiblings (M d s b z : ℤ) (bad : (2*d-s) % (2*M) ≠ 0) :
    (2*(d+M*b+M*z)-s) % (2*M) ≠ 0 := by
  rw [show 2*(d+M*b+M*z)-s = 2*d-s + (b+z)*(2*M) by ring,
      Int.add_mul_emod_self_right]
  exact bad

def Short (n t : ℤ) : Prop :=
  ∃ x : ℤ, (x - t) % 8 = 0 ∧ -n ≤ 3*x ∧ 3*x ≤ n ∧ x % 2 = n % 2

variable {A D : Type*}

-- The hub is implicit. P and E point along positive inner and outer
-- windings, respectively. N records the undirected cross edges.
structure Tests (P : A → A → Prop) (N : A → D → Prop) (E : D → D → Prop) : Prop where
  pinned : ∀ a, (∃ b, P a b) ∨ (∃ b, P b a)
  inner : ∀ a b c, P a b → P b c → Short 4 2
  outer : ∀ p q r s, E p q → E q r → E r s → Short 7 3
  start : ∀ a b p q r, P a b → N b p → E p q → E q r → Short 7 3
  finish : ∀ p q r a b, E p q → E q r → N a r → P a b → Short 7 3
  both : ∀ a b p q c d, P a b → N b p → E p q → N c q → P c d → Short 7 3

def Pos (P : A → A → Prop) (N : A → D → Prop) (p : D) : Prop :=
  ∃ a b, N a p ∧ P a b

def Up (P : A → A → Prop) (N : A → D → Prop) (E : D → D → Prop) (p : D) : Prop :=
  ∃ q, E p q ∧ (Pos P N q ∨ ∃ r, E q r)

open Classical in
noncomputable def innerHeight (P : A → A → Prop) (a : A) : ℤ :=
  if ∃ b, P a b then 1 else -1

open Classical in
noncomputable def height (P : A → A → Prop) (N : A → D → Prop)
    (E : D → D → Prop) (p : D) : ℤ :=
  if Up P N E p then 2 else if Pos P N p ∨ (∃ q, E p q) then 0 else -2

/-- Construct simultaneous heights from five families of closed-walk tests.
The formula works for arbitrary relations and requires no choice of a slice. -/
theorem shortRecovery {P : A → A → Prop} {N : A → D → Prop} {E : D → D → Prop}
    (h : Tests P N E) :
    (∀ a, innerHeight P a = 1 ∨ innerHeight P a = -1) ∧
    (∀ a b, P a b → innerHeight P a - innerHeight P b = 2) ∧
    (∀ a p, N a p → innerHeight P a - height P N E p = 1 ∨
                    innerHeight P a - height P N E p = -1) ∧
    (∀ p q, E p q → height P N E p - height P N E q = 2 ∨
                    height P N E p - height P N E q = 4) := by
  classical
  have two : ¬Short 4 2 := by rintro ⟨x, h₁, h₂, h₃, h₄⟩; omega
  have three : ¬Short 7 3 := by rintro ⟨x, h₁, h₂, h₃, h₄⟩; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    unfold innerHeight
    split <;> omega
  · intro a b ab
    have ha : ∃ c, P a c := ⟨b, ab⟩
    have hb : ¬∃ c, P b c := fun ⟨c, bc⟩ => two (h.inner a b c ab bc)
    simp [innerHeight, ha, hb]
  · intro a p ap
    rcases h.pinned a with ⟨b, ab⟩|⟨b, ba⟩
    · have ha : ∃ c, P a c := ⟨b, ab⟩
      have hp : Pos P N p := ⟨a, b, ap, ab⟩
      simp only [innerHeight, ha, ite_true, height, hp, true_or]
      split <;> omega
    · have ha : ¬∃ c, P a c := fun ⟨c, ac⟩ => two (h.inner b a c ba ac)
      have hp : ¬Up P N E p := by
        rintro ⟨q, pq, ⟨c, d, cq, cd⟩|⟨r, qr⟩⟩
        · exact three (h.both b a p q c d ba ap pq cq cd)
        · exact three (h.start b a p q r ba ap pq qr)
      simp only [innerHeight, ha, ite_false, height, hp]
      split <;> omega
  · intro p q pq
    have hq : ¬Up P N E q := by
      rintro ⟨r, qr, ⟨a, b, ar, ab⟩|⟨s, rs⟩⟩
      · exact three (h.finish p q r a b pq qr ar ab)
      · exact three (h.outer p q r s pq qr rs)
    have hp : Pos P N p ∨ (∃ r, E p r) := Or.inr ⟨q, pq⟩
    have step : Pos P N q ∨ (∃ r, E q r) → Up P N E p := fun h' => ⟨q, pq, h'⟩
    simp only [height, hp, hq, ite_true, ite_false]
    split_ifs <;> first | omega | solve_by_elim

theorem descending (v w : ℤ) (h : v-w = 2 ∨ v-w = 4) :
    v % 3 ≠ w % 3 ∧ ∃ y : ℤ, (y = 1 ∨ y = -1) ∧ v+y-w = 3 := by
  refine ⟨by omega, 3-(v-w), ?_⟩
  omega

def nae (a b c : Bool) : Prop := ¬(a = b ∧ b = c)

theorem splitClause : ∀ a b c : Bool, (a ∨ b ∨ c) ↔
    ∃ s : Bool, nae a b s ∧ nae (!s) c false := by
  unfold nae
  decide

theorem triangle : ∀ a b c : Bool, nae a b c ↔
    ∃ x y z : Fin 3, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      x ≠ (if a then 1 else 2) ∧ y ≠ (if b then 1 else 2) ∧
      z ≠ (if c then 1 else 2) := by
  unfold nae
  decide

/-- Scaled closed-walk condition using a candidate x + M*b.
Unscaled parity is an explicit hypothesis, since even subdivision loses it. -/
theorem subdivision (t n x M : ℤ) (ht : 0 < t) (hm : M % 2 = 0)
    (par : x % 2 = n % 2) :
    (∃ b : ℤ, -(t*n) ≤ 3*(t*x + t*M*b) ∧ 3*(t*x + t*M*b) ≤ t*n ∧
        (t*x + t*M*b) % 2 = (t*n) % 2) ↔
    (∃ b : ℤ, -n ≤ 3*(x + M*b) ∧ 3*(x + M*b) ≤ n ∧
        (x + M*b) % 2 = n % 2) := by
  apply exists_congr
  intro b
  have h : (x + M*b) % 2 = n % 2 := by
    rw [Int.add_emod, Int.mul_emod M b, hm, par]
    simp
  have hh : (t*x + t*M*b) % 2 = (t*n) % 2 := by
    rw [mul_assoc, ← mul_add, Int.mul_emod, h, ← Int.mul_emod]
  rw [show 3*(t*x + t*M*b) = t*(3*(x+M*b)) by ring, ← mul_neg,
      mul_le_mul_iff_right₀ ht, mul_le_mul_iff_right₀ ht]
  simp [h, hh]

end WindingLift
