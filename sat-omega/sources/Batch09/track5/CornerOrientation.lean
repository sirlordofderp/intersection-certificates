import Mathlib.Data.Fintype.Prod

namespace SAT.B09.CornerOrientation

abbrev Tag := Bool × Bool
def flip (f x : Tag) : Tag := (Bool.xor f.1 x.1, Bool.xor f.2 x.2)
def join (u v : Tag) : Tag := (u.1 || v.1, u.2 || v.2)
def meet (u v : Tag) : Tag := (u.1 && v.1, u.2 && v.2)
def member (f : Tag) (q : Bool) (x : Tag) : Prop :=
  flip f x ≠ (Bool.not q,true)
def closed (f : Tag) (q : Bool) : Prop :=
  ∀ u v, member f q u → member f q v → member f q (meet u v) ∧ member f q (join u v)
instance (f : Tag) (q : Bool) (x : Tag) : Decidable (member f q x) :=
  inferInstanceAs (Decidable (flip f x ≠ (Bool.not q,true)))
instance (f : Tag) (q : Bool) : Decidable (closed f q) :=
  inferInstanceAs (Decidable (∀ u v, member f q u → member f q v →
     member f q (meet u v) ∧ member f q (join u v)))

theorem slice0_membership : ∀ x, member (false,false) false x ↔ x ≠ (true,true) := by decide
theorem slice1_membership : ∀ x, member (false,false) true x ↔ x ≠ (false,true) := by decide
theorem exact_orientation_obstruction : ∀ f : Tag, ∀ q : Bool,
    closed f q ↔ Bool.xor f.1 f.2 = Bool.not q := by decide
theorem no_orientation_for_both_slices : ∀ f : Tag, ¬ (closed f false ∧ closed f true) := by decide

end SAT.B09.CornerOrientation
