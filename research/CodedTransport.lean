import LocalHit
import Mathlib.Data.Finset.Lattice.Lemmas

/- On one fixed setting of the high-impact parameters, a seed is a set of
changes to the remaining parameters. No bound is imposed on the number of
different local sums which may witness the predicate. -/
namespace CodedTransport
open Finset

variable {ι J K α β : Type*} [DecidableEq ι]

/-- On every interval ending at a visible seed, there is a visible seed
within t additions of the lower endpoint. -/
def FaceHit (visible : Finset ι → Prop) (t : ℕ) : Prop :=
  ∀ X, visible X → ∀ A ⊆ X, ∃ Y ⊆ X, A ⊆ Y ∧ visible Y ∧ (Y \ A).card ≤ t

/-- Each point can use a different sum. The sum must be sound on the whole
slice, and each of its summands must see at most t coordinates. -/
theorem from_sums [Field K] (visible : Finset ι → Prop) (t : ℕ)
    (w : ∀ X, visible X →
      ∃ (I : Finset J) (S : J → Finset ι) (g : J → Finset ι → K),
      (∀ j ∈ I, (S j).card ≤ t) ∧
      (∀ j ∈ I, ∀ a ∉ S j, ∀ T, g j (insert a T) = g j T) ∧
      (∀ T, (∑ j ∈ I, g j T) ≠ 0 → visible T) ∧ (∑ j ∈ I, g j X) ≠ 0) :
    FaceHit visible t := by
  intro X hx A ha
  obtain ⟨I,S,g,sz,blind,sound,hit⟩ := w X hx
  have h : ∑ j ∈ I, g j (A ∪ X) ≠ 0 := by
    rwa [union_eq_right.mpr ha]
  obtain ⟨T,sub,nz,j,hj,ts⟩ := LocalHit.extract I S
    (fun j T => g j (A ∪ T)) (by
      intro j hj i hi T
      rw [union_insert, blind j hj i hi]) X h
  refine ⟨A ∪ T, union_subset ha sub, subset_union_left, sound _ nz, ?_⟩
  have ht : (A ∪ T) \ A ⊆ T := by
    intro a hmem
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hmem
    exact (mem_union.mp hu).resolve_left hn
  exact le_trans (card_le_card (Subset.trans ht ts)) (sz j hj)

/-- One can delete seed bits down to weight t without changing the decoded
label, provided visible comparable seeds agree within t+1 changes. -/
theorem shrink (visible : Finset ι → Prop) (t : ℕ) (label : Finset ι → α)
    (faces : FaceHit visible t)
    (locality : ∀ X Y, visible X → visible Y → Y ⊆ X →
      (X \ Y).card ≤ t + 1 → label X = label Y)
    (X : Finset ι) (hx : visible X) :
    ∃ Y ⊆ X, visible Y ∧ label Y = label X ∧ Y.card ≤ t := by
  classical
  let F := X.powerset.filter (fun Y => visible Y ∧ label Y = label X)
  have start : X ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl X), hx, rfl⟩
  obtain ⟨Y,hy,minimal⟩ := exists_min_image F Finset.card ⟨X,start⟩
  obtain ⟨sub,vy,eq⟩ := mem_filter.mp hy
  have yx := mem_powerset.mp sub
  refine ⟨Y,yx,vy,eq,?_⟩
  by_contra big
  obtain ⟨A,ay,size⟩ := Finset.exists_subset_card_eq (Nat.sub_le Y.card (t+1))
  obtain ⟨Z,zy,az,vz,small⟩ := faces Y vy A ay
  rw [card_sdiff_of_subset az] at small
  have close : (Y \ Z).card ≤ t+1 := by
    rw [card_sdiff_of_subset zy]
    have := card_le_card az
    omega
  have zeq := (locality Y Z vy vz zy close).symm.trans eq
  have hz : Z ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans zy yx),vz,zeq⟩
  have := minimal Z hz
  omega

/-- One call to a certified centre reader per high-impact setting suffices.
The reader need not know the visible predicate. -/
theorem recover (visible : β → Finset ι → Prop) (t : ℕ)
    (label : β → Finset ι → α) (read : β → Option α)
    (faces : ∀ b, FaceHit (visible b) t)
    (locality : ∀ b X Y, visible b X → visible b Y → Y ⊆ X →
      (X \ Y).card ≤ t + 1 → label b X = label b Y)
    (decode : ∀ b X, visible b X → X.card ≤ t → read b = some (label b X))
    (b : β) (X : Finset ι) (hx : visible b X) :
    read b = some (label b X) := by
  obtain ⟨Y,_,vy,eq,small⟩ := shrink _ t (label b) (faces b) (locality b) X hx
  rw [decode b Y vy small, eq]

end CodedTransport
