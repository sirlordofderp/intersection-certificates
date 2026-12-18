import Std

/- SAT-Ω C61/G3, C68/G3, C80/G3. Trevor Ponto and Dots. -/
namespace OmegaRepair

variable {I A : Type}

structure Repair (ok : (I → A) → Prop) (keep : I → A → Prop) where
  run : I → (I → A) → (I → A)
  safe : ∀ i x, ok x → ok (run i x)
  fixed : ∀ i x, ok x → keep i (run i x i)
  frame : ∀ i x j, j ≠ i → run i x j = x j

/-- Apply each map to the current assignment. A repeat is allowed
only because the target predicate for that coordinate stays fixed. -/
theorem serial {ok : (I → A) → Prop} {keep : I → A → Prop}
    (r : Repair ok keep) (order : List I) (x : I → A) (hx : ok x) :
    let y := order.foldl (fun s i => r.run i s) x
    ok y ∧ ∀ j, (j ∈ order ∨ keep j (x j)) → keep j (y j) := by
  induction order generalizing x with
  | nil => simpa using And.intro hx (show ∀ j, keep j (x j) → keep j (x j) from fun _ h => h)
  | cons i is ih =>
    obtain ⟨h,k⟩ := ih _ (r.safe i x hx)
    refine ⟨h,fun j hj => k j ?_⟩
    by_cases eq : j = i
    · subst j
      exact .inr (r.fixed i x hx)
    · rw [r.frame i x j eq]
      simpa [eq] using hj

/-- Each factor only needs to handle input contexts containing all
projections of genuine models. The local output must agree with the
joint policy on that factor, including all simultaneous writes. -/
theorem joint {X F : Type} {U V : F → Type}
    (read : ∀ i, X → U i) (view : ∀ i, X → V i)
    (valid : ∀ i, V i → Prop) (allowed : ∀ i, U i → Prop)
    (policy : X → X) (localOut : ∀ i, U i → V i)
    (covers : ∀ x, (∀ j, valid j (view j x)) → ∀ i, allowed i (read i x))
    (coherent : ∀ i x, view i (policy x) = localOut i (read i x))
    (test : ∀ i u, allowed i u → valid i (localOut i u))
    (x : X) (hx : ∀ j, valid j (view j x)) :
    ∀ i, valid i (view i (policy x)) := by
  intro i
  rw [coherent]
  exact test _ _ (covers x hx i)

def target (x y : Fin 3) := x ≠ 1 ∨ y ≠ 1
def repair (a b : Fin 3) : Fin 3 := if a = 0 then (if b = 1 then 2 else 1) else a

theorem stale :
    (∀ a b : Fin 3, target a b →
      repair a b ≠ 0 ∧ repair b a ≠ 0 ∧ target (repair a b) b ∧ target a (repair b a)) ∧
    ¬ target (repair 0 0) (repair 0 0) ∧
    target (repair 0 0) (repair 0 (repair 0 0)) ∧
    target (repair 0 (repair 0 0)) (repair 0 0) := by
  unfold target
  decide

end OmegaRepair
