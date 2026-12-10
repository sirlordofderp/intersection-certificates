import QuadraticWitness

namespace FullSpanTarget
open Finset

variable {I K : Type*} [AddCommGroup K]

/-- Evaluation of a squarefree polynomial on the support of a Boolean assignment. -/
def eval (a : Finset I → K) (x : Finset I) := ∑ t ∈ x.powerset, a t

/-- Graphs of distinct nonconstant squarefree monomials have no affine relation.
Allowing coefficients for every monomial gives the same uniqueness argument. -/
theorem coefficient_unique (a : Finset I → K) (h : ∀ x, eval a x = 0) : ∀ x, a x = 0 := by
  classical
  intro x
  induction x using Finset.strongInduction with
  | H s ih =>
    have mem : s ∈ s.powerset := mem_powerset.mpr (Subset.rfl)
    have zero : ∑ t ∈ s.powerset.erase s, a t = 0 := by
      apply sum_eq_zero
      intro t ht
      obtain ⟨ne,inc⟩ := Finset.mem_erase.mp ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.mp inc) ne)
    have eq := h s
    rw [eval, ← sum_erase_add _ a mem, zero, zero_add] at eq
    exact eq

/-- If the original predicate has a witness, switching the active copy
eliminates all affine laws on both monomial graphs and the selector itself. -/
theorem selected_graphs_span (S : Finset I → Prop) (s : Finset I) (sat : S s)
    (c k : K) (a b : Finset I → K) (a0 : a ∅ = 0) (b0 : b ∅ = 0)
    (left : ∀ x y, S x → c + k + eval a x + eval b y = 0)
    (right : ∀ x y, S y → c + eval a x + eval b y = 0) :
    c = 0 ∧ k = 0 ∧ (∀ x, a x = 0) ∧ ∀ y, b y = 0 := by
  classical
  have ea : eval a ∅ = 0 := by simp [eval,a0]
  have eb : eval b ∅ = 0 := by simp [eval,b0]
  have left0 := left s ∅ sat
  rw [eb, add_zero] at left0
  have zb y : eval b y = 0 := by simpa [left0] using left s y sat
  have right0 := right ∅ s sat
  rw [ea,zb,add_zero,add_zero] at right0
  have za x : eval a x = 0 := by simpa [right0,zb] using right x s sat
  exact ⟨right0, by simpa [right0,za] using left0, coefficient_unique a za, coefficient_unique b zb⟩


/-- Splitting clauses into width three preserves affine fullness if each
new coordinate can be toggled somewhere without disturbing any other value. -/
theorem toggles_descend {X : Type*} (P : X → Finset I → Prop) (base : X → K)
    (a : I → K) [DecidableEq I]
    (law : ∀ x z, P x z → base x + ∑ i ∈ z, a i = 0)
    (toggle : ∀ i, ∃ x z, i ∉ z ∧ P x z ∧ P x (insert i z)) :
    (∀ i, a i = 0) ∧ ∀ x, (∃ z, P x z) → base x = 0 := by
  have zero (i : I) : a i = 0 := by
    obtain ⟨x,z,hi,h0,h1⟩ := toggle i
    have e := law x (insert i z) h1
    rw [sum_insert hi, add_left_comm, law x z h0, add_zero] at e
    exact e
  exact ⟨zero, fun x ⟨z,hz⟩ => by simpa [zero] using law x z hz⟩

/-! The dense 24-input benchmark. Coefficients are packed by output, and
quadratic edges are in lexicographic order. These 25 witnesses suffice to
certify the full affine dimension without exhaustively searching the cube. -/
private def linearCoeffs : Array Nat := #[151909,230127,137356,8348,64301,74036,174209,252127,167011,174147,54089,33652,
  199756,91328,72645,230621,194835,115543,214663,7505,138279,234928,193105,34045]
private def edgeCoeffs : Array Nat := #[15547,168104,52948,162419,185367,120760,222795,252178,13939,46282,207732,158530,
  82106,29780,65657,253125,85211,37960,204817,134493,178464,218265,137203,231538,
  255808,25576,106793,229975,12866,220895,215750,82775,191611,198306,88062,59525,
  193375,40323,81318,42625,136416,80935,182318,216595,76386,121063,205652,259270,
  41413,234315,153644,55171,128972,113617,135352,16881,44774,153018,53735,159718,
  208105,153438,2346,23226,122436,160265,79488,29429,50100,220468,63149,120939,
  118933,26027,123572,256521,167380,247470,228903,86972,162994,243687,118799,74717,
  221871,139808,239236,150175,259088,207221,64758,18305,251076,9734,211236,38974,
  159179,100892,48981,208761,247029,189604,117026,28281,220521,192509,109054,49716,
  153936,5062,109604,125624,136162,238510,63036,237507,58349,115423,204968,209285,
  189895,50776,44904,41838,80025,251230,66254,175933,24060,45296,212188,88436,
  42795,202585,65319,15076,63416,48930,14587,210680,132689,61924,55835,109884,
  176153,112806,261079,124835,81503,81199,134223,65140,8206,209968,167782,198965,
  104690,248154,198104,10968,216370,41391,168753,223509,42593,81906,198448,207821,
  7628,79491,95124,103183,170895,175608,202731,111749,83977,137644,189219,9452,
  139599,224068,237907,162242,136234,67146,153927,124480,66961,167480,184841,244566,
  141667,5749,138336,242762,56199,154229,254578,10774,151074,95804,73933,189962,
  197807,29484,9624,154283,135056,146992,243104,150638,260764,6981,80046,5019,
  68418,252941,31892,43257,201934,48786,153867,149199,6349,4755,220505,191945,
  93185,200292,52370,88186,238274,157798,108115,126752,9175,179905,196049,46040,
  77132,7630,126814,24785,65070,244635,116888,258343,125707,69336,239944,191391,
  125363,60581,118528,156928,206361,102225,86287,146873,254567,238535,242331,229082,
  117818,244342,189682,217779,215807,125124,6204,52465,113227,217228,94751,169297]
private def samples : List Nat := [126244,381522,437098,570671,1050294,1223736,1331231,1494475,1516461,2112747,2352327,2481469,
  2710615,2903627,2926940,3477704,4072846,4270037,4518166,5130899,5863845,5965508,6097299,6380909,
  8452631]

private def denseValue (x : Nat) : Nat :=
  let lin := (List.range 24).foldl (fun v i => if x.testBit i then v ^^^ linearCoeffs[i]! else v) 120220
  (List.range 24).foldl (fun v i =>
    if x.testBit i then ((List.range (23-i)).foldl (fun w k =>
      if x.testBit (i+1+k) then w ^^^ edgeCoeffs[23*i-i*(i-1)/2+k]! else w) v) else v) lin

private def independentPivots (rows : List Nat) : List Nat :=
  rows.foldl (fun piv row =>
    let reduced := piv.foldl (fun w p => min w (w ^^^ p)) row
    if reduced == 0 then piv else piv ++ [reduced]) []

set_option maxRecDepth 10000 in
theorem dense_witness_table : samples.all (fun x => x < 2^24 && denseValue x == 211615) = true := by
  decide

set_option maxRecDepth 10000 in
theorem dense_affine_pivots : (independentPivots (samples.map (· ^^^ 126244))).length = 24 := by
  decide

/-- A nonnegative comparison measure supported where a proposed lower
certificate is nonpositive rules out a positive reference expectation when
the two measures agree on all the chosen features. No independence is assumed. -/
theorem matched_moments_obstruction {X J : Type*} (s : Finset X) (features : Finset J)
    (f : J → X → ℚ) (c : J → ℚ) (reference bad : X → ℚ)
    (matched : ∀ i ∈ features, ∑ x ∈ s, reference x * f i x = ∑ x ∈ s, bad x * f i x)
    (nonneg : ∀ x ∈ s, 0 ≤ bad x)
    (off : ∀ x ∈ s, bad x ≠ 0 → ∑ i ∈ features, c i * f i x ≤ 0) :
    ∑ x ∈ s, reference x * (∑ i ∈ features, c i * f i x) ≤ 0 := by
  have expand (w : X → ℚ) :
      ∑ x ∈ s, w x * (∑ i ∈ features, c i * f i x) =
        ∑ i ∈ features, c i * (∑ x ∈ s, w x * f i x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [expand, Finset.sum_congr rfl (fun i hi => congrArg (c i * ·) (matched i hi)), ← expand]
  apply Finset.sum_nonpos
  intro x hx
  by_cases h : bad x = 0
  · simp [h]
  · exact mul_nonpos_of_nonneg_of_nonpos (nonneg x hx) (off x hx h)

end FullSpanTarget
