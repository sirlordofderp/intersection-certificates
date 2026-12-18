namespace SAT.B13.MissingMeetCorner

abbrev Tag := Bool × Bool
def zero : Tag := (false,false)
def meet (u v : Tag) : Tag := (u.1 && v.1, u.2 && v.2)
def flip (m z : Tag) : Tag := (Bool.xor m.1 z.1, Bool.xor m.2 z.2)
def comp (q : Tag) : Tag := (!q.1,!q.2)

-- Exact meet-only classification of a four-corner square with one corner removed.
theorem missing_corner_criterion (c : Tag) :
    (∀ u v : Tag, u ≠ c → v ≠ c → meet u v ≠ c) ↔ c ≠ zero := by
  constructor
  · intro h eq
    subst c
    exact h (false,true) (true,false) (by decide) (by decide) rfl
  · intro hn u v hu hv
    rcases c with ⟨a,b⟩
    rcases u with ⟨i,j⟩
    rcases v with ⟨k,l⟩
    cases a <;> cases b <;> cases i <;> cases j <;> cases k <;> cases l <;>
      simp [zero,meet] at *

-- The tag can select any omitted corner, even after one fixed bit orientation.
theorem no_common_meet_orientation (m : Tag) :
    ∃ q u v : Tag, u ≠ flip m (comp q) ∧ v ≠ flip m (comp q) ∧
      meet u v = flip m (comp q) := by
  refine ⟨comp m, (false,true), (true,false), ?_⟩
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> decide

-- If a projection has exactly those three corners, no auxiliary information
-- can restore meet closure of the full relation with its ordinary product meet.
theorem auxiliary_coordinates_do_not_rescue {A : Type} (op : A → A → A)
    (R : Tag → A → Prop) (proj : ∀ z, (∃ a, R z a) ↔ z ≠ zero) :
    ¬ (∀ z w a b, R z a → R w b → R (meet z w) (op a b)) := by
  intro hc
  obtain ⟨a, ha⟩ := (proj (false,true)).2 (by decide)
  obtain ⟨b, hb⟩ := (proj (true,false)).2 (by decide)
  exact (proj zero).1 ⟨op a b, hc _ _ a b ha hb⟩ rfl

end SAT.B13.MissingMeetCorner
