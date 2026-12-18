# Batch 09: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. This is negative-result and elementary mathematical material, not a new solver.

## CornerOrientation.lean
SHA-256: `cb7c9d69feacaa6f094313c4ce2de48962024b0f5230c1593ddf98e17af1c162`
Checked declarations: SAT.B09.CornerOrientation.slice0_membership, SAT.B09.CornerOrientation.slice1_membership, SAT.B09.CornerOrientation.exact_orientation_obstruction, SAT.B09.CornerOrientation.no_orientation_for_both_slices.
- Source record: SAT-C06-G6 (832c66af786de10570e2f00b9fee7480b766bc21df4fb586f1eaeb645a44933b)
- Verified portion: For the two Boolean tag-square fibres that omit 11 and 01 respectively, an explicit truth-functional characterization identifies exactly which orientations yield a sublattice for each fibre; no coordinate flips make both fibres sublattices simultaneously.
- Not established: Only the two finite pinned fibres and their orientation obstruction; not the CNF construction, complexity, arbitrary auxiliary variables or submodular penalties.

## CutBudget.lean
SHA-256: `b81d0564b8c614f3d230913470bd916e4a2d27fbac3cf70e99918607c9083917`
Checked declarations: SAT.B09.CutBudget.uniform_iff_cut_subset, SAT.B09.CutBudget.attained_budget_iff_cut.
- Source record: SAT-C38-G6 (d417603220bafe2407f703b29c65ee60b12ffc11b99dc6ce19473e6065c1001b)
- Verified portion: For arbitrary finite selected edge sets with the specified Boolean XOR constraints, uniform feasibility for both boundary bits is equivalent to inclusion in a two-colour cut. Every attainable budget on one side is attainable on the other, yielding equality of optimal cardinalities as equality of budget spectra.
- Not established: Does not formalize complexity, parity subdivision formula, girth, probabilities, or practical optimization. No cut optimization procedure is provided.

## TagJoin.lean
SHA-256: `836c4f999c73cc05b23f104e430b3836ab16010f3f8f1dbb650811a3f6390dec`
Checked declarations: SAT.B09.TagJoin.tagged_nonempty, SAT.B09.TagJoin.closure_iff_total, SAT.B09.TagJoin.omitted_diagonal_witness.
- Source record: SAT-C05-G6 (af90403d1350ed23112d562890b5d8b37698c8bc8ce69710ddfc0a10cd7ad9da)
- Verified portion: In the union containing all tags except 11, with 11 present precisely over D, the union is join-closed iff every x satisfies D. For a missing x the formal proof exhibits two admitted tags whose join is excluded. The proof uses only idempotence of the underlying coordinate join and does not need a complexity hypothesis.
- Not established: Does not formalize DNF representation, certificate sizes, many-one complexity classification, branch-selection example, or an algorithm.

## CanonicalLift.lean
SHA-256: `cd4f669ded1f7fab8f0382774735ea672cea789c48379591efc478c167de9846`
Checked declarations: SATOmega.C44.CanonicalLift.trivial_lift, SATOmega.C44.CanonicalLift.zero_fibre, SATOmega.C44.CanonicalLift.zero_iff, SATOmega.C44.CanonicalLift.one_iff.
- Source record: SAT-C44-G6 (30a9a35a5ff761430973d97cf09fa7369e0d3be222657fd47b0de25a839a309c)
- Verified portion: For the source guarded by the first Boolean private coordinate, setting the guard true admits any payload, but the guard bit of a minimal lift ordered false first equals false exactly when the underlying predicate has a witness. The complementary true-bit statement assumes a nonempty payload domain.
- Not established: Abstract predicate rather than parser/CNF. FirstBit compares only the leading bit; no suffix minimizer, reduction or complexity class proof.

## DoubleIncidence.lean
SHA-256: `34f608482738853bbeabc6befaf6be7f06250a760315e39d7f5774c07bbd0279`
Checked declarations: SATOmega.C75.DoubleIncidence.port_sum, SATOmega.C75.DoubleIncidence.total_twice, SATOmega.C75.DoubleIncidence.no_odd_charge.
- Source record: SAT-C75-G6 (2b9c424c6edd147f4e4fd8e7ae067a1264f0f14bac8f0df49cdc9b1e83ba4a09)
- Verified portion: Each finite labelled edge has one head and one tail: total weighted vertex incidence is twice the sum of edge weights; if total prescribed charge is odd, no assignment can satisfy all local counts with those parities, even allowing arbitrary natural weights. Separate head/tail functions count a loop twice.
- Not established: Local equivalence of Boolean rows with forbidden clauses, connectedness or expanders, resolution width and size lower bounds, compilation costs, and polynomial-time algorithms are not proved. No unrestricted lower bound.

## FibreTable.lean
SHA-256: `9f115337a9c080c97e7877f35f8b0e2326bd5248d85db3d2a7d13be9b3e0439c`
Checked declarations: SATOmega.C77.FibreTable.balanced, SATOmega.C77.FibreTable.balance_both, SATOmega.C77.FibreTable.both_outputs, SATOmega.C77.FibreTable.shifts_vary.
- Source record: SAT-C77-G6 (54bce60773f6f55975fff0ac36064de878b7ac919da014a70515c25610e54995)
- Verified portion: For the exact listed 16-entry table, both truth fibres have cardinality eight; both outputs occur; for each nonzero four-bit XOR shift there exist inputs displaying opposite Boolean derivatives. Closed finite verifications by kernel reduction.
- Not established: Not a theorem about functions of any size, full affine spans, cofactors, all coordinatewise polymorphisms, graphs, CNF packet encoding, or runtime.
