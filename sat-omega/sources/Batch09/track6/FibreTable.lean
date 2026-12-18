import Mathlib.Data.Fintype.Card

namespace SATOmega.C77.FibreTable

def gate (n : Fin 16) : Bool := [0,1,3,4,5,6,9,10].contains n.val
def shifted (x h : Fin 16) : Fin 16 := ⟨(Nat.xor x.val h.val) % 16, Nat.mod_lt _ (by decide)⟩
def diff (h x : Fin 16) : Bool := xor (gate (shifted x h)) (gate x)

theorem balanced : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List (Fin 16)).filter gate).length = 8 := by decide

theorem balance_both : ∀ b : Bool, ((Finset.univ : Finset (Fin 16)).filter (fun x => gate x = b)).card = 8 := by decide

theorem both_outputs : (∃ x, gate x = true) ∧ (∃ x, gate x = false) := by
  exact ⟨⟨0,rfl⟩,⟨2,rfl⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem shifts_vary : ∀ h : Fin 16, h ≠ 0 → ∃ x y : Fin 16, diff h x ≠ diff h y := by decide

end SATOmega.C77.FibreTable
