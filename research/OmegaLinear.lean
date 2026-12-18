import Std

/- SAT-Ω C76 G3 (Trevor Ponto and Dots). A concrete elimination and
reverse substitution procedure on any fixed outer fibre over F₂. -/
namespace OmegaLinear

def dot : List Bool → List Bool → Bool
  | a :: as, x :: xs => (a && x) ^^ dot as xs
  | _, _ => false

def plus : List Bool → List Bool → List Bool
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a ^^ b) :: plus as bs

theorem linear (a b x : List Bool) :
    dot (plus a b) x = (dot a x ^^ dot b x) := by
  induction a generalizing b x with
  | nil => cases x <;> simp [plus, dot]
  | cons a as ih =>
    cases b with
    | nil => cases x <;> simp [plus, dot]
    | cons b bs =>
      cases x with
      | nil => simp [plus, dot]
      | cons x xs =>
        simp only [plus, dot, ih]
        cases a <;> cases b <;> cases x <;> simp [Bool.xor_comm]

structure Row where
  coeff : List Bool
  rhs : Bool

def value (r : Row) (x : List Bool) := dot r.coeff x ^^ r.rhs

def valid (rs : List Row) (x : List Bool) := ∀ r ∈ rs, value r x = false

def active (r : Row) := r.coeff.headD false

def tail (r : Row) : Row := ⟨r.coeff.tail, r.rhs⟩

def pick : List Row → Row
  | [] => ⟨[],false⟩
  | r :: rs => if active r then tail r else pick rs

def reduce (p r : Row) : Row :=
  if active r then ⟨plus r.coeff.tail p.coeff, r.rhs ^^ p.rhs⟩ else tail r

theorem split_value (r : Row) (y : Bool) (xs : List Bool) :
    value r (y :: xs) = ((active r && y) ^^ value (tail r) xs) := by
  cases r with
  | mk a b => cases a <;> simp [value, active, tail, dot]

theorem substitution (r p : Row) (xs : List Bool) :
    value (reduce p r) xs = value r (value p xs :: xs) := by
  rw [split_value]
  cases h : active r <;> simp [reduce, h, value, linear, tail,
    Bool.xor_comm, Bool.xor_left_comm]

theorem forced (rs : List Row) (y : Bool) (xs : List Bool)
    (ok : valid rs (y :: xs)) :
    value (pick rs) xs = y ∨ ∀ r ∈ rs, active r = false := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := ok r (by simp)
    rw [split_value] at head
    cases h : active r with
    | true =>
      left
      simp [pick,h]
      rw [h] at head
      cases y <;> cases v : value (tail r) xs <;> simp_all
    | false =>
      have ht : valid rs (y :: xs) := fun u hu => ok u (by simp [hu])
      simpa [pick,h] using ih ht

theorem eliminate (rs : List Row) (xs : List Bool) :
    (∃ y, valid rs (y :: xs)) ↔ valid (rs.map (reduce (pick rs))) xs := by
  constructor
  · rintro ⟨y,ok⟩ u hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    rw [substitution]
    rcases forced rs y xs ok with eq | off
    · rw [eq]; exact ok r hr
    · have hv := ok r hr
      rw [split_value,off r hr] at hv ⊢
      exact hv
  · intro h
    refine ⟨value (pick rs) xs, fun r hr => ?_⟩
    rw [← substitution]
    exact h _ (List.mem_map.mpr ⟨r,hr,rfl⟩)

def recover : Nat → List Row → List Bool
  | 0, _ => []
  | n+1, rs =>
    let p := pick rs
    let xs := recover n (rs.map (reduce p))
    value p xs :: xs

theorem length (n : Nat) (rs : List Row) : (recover n rs).length = n := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih => simp [recover,ih]

/-- Recheck the recovered word to decide feasibility on this fibre.
Coefficients outside the declared n variables multiply zero. -/
theorem exact_recovery (n : Nat) (rs : List Row) :
    (∃ x, x.length = n ∧ valid rs x) ↔ valid rs (recover n rs) := by
  constructor
  · induction n generalizing rs with
    | zero =>
      rintro ⟨x,hx,h⟩
      rw [List.length_eq_zero_iff.mp hx] at h
      exact h
    | succ n ih =>
      rintro ⟨x,hx,h⟩
      cases x with
      | nil => simp at hx
      | cons y xs =>
        have step := (eliminate rs xs).mp ⟨y,h⟩
        have tailOk := ih _ ⟨xs, by simpa using hx, step⟩
        intro r hr
        simp only [recover]
        rw [← substitution]
        exact tailOk _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · exact fun h => ⟨_,length n rs,h⟩

end OmegaLinear
