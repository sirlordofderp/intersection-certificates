import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace GSD.SAT.C012

/-- Per edge, exactly one direction of the implication pair is false iff bits differ. -/
def jumps (a b : Bool) : Nat := if a = b then 0 else 1

def violations (p q : Bool) : Nat := (if p = true ∧ q = false then 1 else 0) +
  (if q = true ∧ p = false then 1 else 0)

theorem paired_implications_count (p q : Bool) : violations p q = jumps p q := by
  cases p <;> cases q <;> rfl

/-- Walk through the tail then return to the nominated endpoint. -/
def edgeCost : Bool → List Bool → Bool → Nat
  | a, [], t => jumps a t
  | a, b :: rest, t => jumps a b + edgeCost b rest t

theorem different_endpoints_cost {a t : Bool} (rest : List Bool) (h : a ≠ t) :
    1 ≤ edgeCost a rest t := by
  induction rest generalizing a with
  | nil => simp [edgeCost, jumps, h]
  | cons b bs ih =>
    by_cases hab : a = b
    · subst b
      simpa [edgeCost, jumps] using ih h
    · simp [edgeCost,jumps,hab]

theorem closed_mixed_cost (a : Bool) (rest : List Bool) (h : ∃ b ∈ rest, b ≠ a) :
    2 ≤ edgeCost a rest a := by
  induction rest with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hab : a = b
    · subst b
      have htail : ∃ c ∈ bs, c ≠ a := by
        obtain ⟨c,hc,hne⟩ := h
        exact ⟨c, (List.mem_cons.mp hc).resolve_left hne, hne⟩
      simpa [edgeCost, jumps] using ih htail
    · have he := different_endpoints_cost bs (Ne.symm hab)
      simp only [edgeCost,jumps,if_neg hab]
      omega

def penalty (a : Bool) (rest : List Bool) : Nat :=
  (if a = true then 0 else 1) + edgeCost a rest a

theorem uniform_cost (a : Bool) (k : Nat) : edgeCost a (List.replicate k a) a = 0 := by
  induction k with
  | zero => simp [edgeCost,jumps]
  | succ k hk => simpa [List.replicate_succ,edgeCost,jumps] using hk

theorem all_zero_and_one_costs (k : Nat) :
    penalty false (List.replicate k false) = 1 ∧ penalty true (List.replicate k true) = 0 := by
  simp [penalty,uniform_cost]

/-- Every nontrivial proper bit flip from all-zero produces a mixed assignment;
the total penalty rises, even if the unit bit changes. -/
theorem mixed_strictly_above_start (a : Bool) (rest : List Bool) (h : ∃ b ∈ rest, b ≠ a) :
    penalty false (List.replicate rest.length false) < penalty a rest := by
  rw [(all_zero_and_one_costs _).1]
  have hc := closed_mixed_cost a rest h
  unfold penalty
  omega

theorem zero_penalty_iff_all_true (a : Bool) (rest : List Bool) :
    penalty a rest = 0 ↔ a = true ∧ ∀ b ∈ rest, b = true := by
  constructor
  · intro h
    have ha : a = true := by
      cases a <;> simp [penalty] at *
    refine ⟨ha, ?_⟩
    intro b hb
    by_contra hne
    have hc := closed_mixed_cost a rest ⟨b,hb, by simpa [ha] using hne⟩
    unfold penalty at h
    omega
  · rintro ⟨rfl,h⟩
    have hu : rest = List.replicate rest.length true := by
      induction rest with
      | nil => rfl
      | cons b bs ih =>
        have hb := h b (by simp)
        have ht := ih (fun c hc => h c (by simp [hc]))
        simpa [hb,List.replicate_succ] using congrArg (List.cons true) ht
    calc
      penalty true rest = penalty true (List.replicate rest.length true) := congrArg (penalty true) hu
      _ = 0 := (all_zero_and_one_costs rest.length).2

#print axioms paired_implications_count
#print axioms different_endpoints_cost
#print axioms closed_mixed_cost
#print axioms uniform_cost
#print axioms all_zero_and_one_costs
#print axioms mixed_strictly_above_start
#print axioms zero_penalty_iff_all_true

end GSD.SAT.C012
