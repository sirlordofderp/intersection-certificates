import Mathlib.Data.Fintype.Prod

namespace SAT.B08.K4LocalGlue
abbrev Bits := Bool × Bool × Bool
def vertex (x : Bits) : Bool := (Bool.xor x.1 (Bool.xor x.2.1 x.2.2)) &&
                                  !(x.1 && x.2.1) && !(x.1 && x.2.2)
def compatible (x y : Bits) : Bool :=
   !(x.1 && y.1) && !(x.2.1 && y.2.1) && !(x.2.2 && y.2.2)
def red : Bits := (true,false,false)
def green : Bits := (false,true,false)
def blue : Bits := (false,false,true)
def clique3 (x y z : Bits) : Bool := vertex x && vertex y && vertex z &&
    compatible x y && compatible x z && compatible y z
def clique4 (x y z t : Bits) : Bool := clique3 x y z && vertex t &&
    compatible x t && compatible y t && compatible z t

theorem one_hot_exact : ∀ x, vertex x = true ↔ x = red ∨ x = green ∨ x = blue := by decide

theorem triangle_feasible : clique3 red green blue = true := rfl

theorem k4_no_consistent_glue : ∀ x y z t, clique4 x y z t = false := by
  decide

end SAT.B08.K4LocalGlue
