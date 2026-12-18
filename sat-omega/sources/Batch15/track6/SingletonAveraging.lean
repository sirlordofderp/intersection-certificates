import Lean

namespace SAT.B15.SingletonAveraging

-- The incidence matrix has one row per equally likely random tape and
-- one column per possible hidden point. A one means the trial succeeds.
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

private theorem add_cols (f g : Nat → Nat) (n : Nat) :
    total (fun j => f j + g j) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [total, h]; omega

private theorem zero_cols (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem exchange (a : Nat → Nat → Nat) (rows cols : Nat) :
    total (fun i => total (a i) cols) rows =
    total (fun j => total (fun i => a i j) rows) cols := by
  induction rows with
  | zero => exact (zero_cols cols).symm
  | succ n ih => simp only [total, ih, add_cols]

private theorem sum_le (f : Nat → Nat) (n bound : Nat)
    (h : ∀ i, i < n → f i ≤ bound) : total f n ≤ n * bound := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt.step hi))) (h n (Nat.lt_succ_self n))

private theorem scale_lower (f : Nat → Nat) (n cap : Nat)
    (h : ∀ j, j < n → cap ≤ 3 * f j) : n * cap ≤ 3 * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.succ_mul, Nat.mul_add]
    exact Nat.add_le_add (ih (fun j hj => h j (Nat.lt.step hj))) (h n (Nat.lt_succ_self n))

-- Lower bound only. The membership-only access model supplies the per-row
-- capacity q+p; no program, private random generator or syntax is assumed.
theorem pointwise_cost (a : Nat → Nat → Nat) (r n q p : Nat) (hr : 0 < r)
    (row : ∀ i, i < r → total (a i) n ≤ q+p)
    (col : ∀ j, j < n → 2*r ≤ 3*total (fun i => a i j) r) :
    2*n ≤ 3*(q+p) := by
  have h1 := scale_lower (fun j => total (fun i => a i j) r) n (2*r) col
  rw [← exchange] at h1
  have h2 := sum_le (fun i => total (a i) n) r (q+p) row
  have hh := Nat.le_trans h1 (Nat.mul_le_mul_left 3 h2)
  have hh' : r*(2*n) ≤ r*(3*(q+p)) := by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh
  exact Nat.le_of_mul_le_mul_left hh' hr

theorem half_cost (a : Nat → Nat → Nat) (r n q p : Nat) (hr : 0 < r)
    (half : 2*p = n)
    (row : ∀ i, i < r → total (a i) n ≤ q+p)
    (col : ∀ j, j < n → 2*r ≤ 3*total (fun i => a i j) r) :
    n ≤ 6*q := by
  have h := pointwise_cost a r n q p hr row col
  omega

end SAT.B15.SingletonAveraging
