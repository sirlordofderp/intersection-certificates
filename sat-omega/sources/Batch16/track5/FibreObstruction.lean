/- Source: SAT Ω40 C25/G6 line 2. Only the unique-fibre obstruction.
   Vector spaces here are the bit cubes, represented extensionally.
   Hidden-port descriptions are not interpreted by the formalization. -/
namespace SAT.B16.FibreObstruction

def plus {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (x i) (y i)

private theorem plus_eq_left {n : Nat} {u v : Fin n → Bool}
    (h : plus u v = u) : v = fun _ => false := by
  funext i
  have hi := congrFun h i
  change Bool.xor (u i) (v i) = u i at hi
  cases hu : u i <;> cases hv : v i <;> simp_all [Bool.xor]

/-- A nonempty fibre-supported predicate cannot be invariant under a shift
    that changes its affine readout. T is the linear part, D the readout;
    only the displayed translation law is needed. -/
theorem invisible_shift_in_kernel {n d : Nat}
    (active : (Fin n → Bool) → Prop) (w : Fin d → Bool)
    (D T : (Fin n → Bool) → Fin d → Bool)
    (law : ∀ x h, D (plus x h) = plus (D x) (T h))
    (hs : ∀ x, active x → D x = w) (hne : ∃ x, active x)
    (v : Fin n → Bool) (inv : ∀ x, active x → active (plus x v)) :
    T v = fun _ => false := by
  obtain ⟨x,hx⟩ := hne
  apply plus_eq_left (u := D x)
  calc
    plus (D x) (T v) = D (plus x v) := (law x v).symm
    _ = w := hs _ (inv x hx)
    _ = D x := (hs _ hx).symm

/-- Thus a readout whose linear part has trivial kernel allows no nonzero
    translation invariance, irrespective of how the predicate was described. -/
theorem trivial_kernel_forbids_nonzero_invisible_shift {n d : Nat}
    (active : (Fin n → Bool) → Prop) (w : Fin d → Bool)
    (D T : (Fin n → Bool) → Fin d → Bool)
    (law : ∀ x h, D (plus x h) = plus (D x) (T h))
    (hs : ∀ x, active x → D x = w) (hne : ∃ x, active x)
    (ker : ∀ v, T v = (fun _ => false) → v = fun _ => false)
    (v : Fin n → Bool) (hv : v ≠ fun _ => false) :
    ¬ (∀ x, active x → active (plus x v)) := by
  intro hi
  exact hv (ker _ (invisible_shift_in_kernel active w D T law hs hne v hi))

end SAT.B16.FibreObstruction
