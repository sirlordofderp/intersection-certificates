# Batch 18: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## ForwardOnlyOr.lean
SHA-256: `ce9a6f530c507661e18fd425feb86aec4510234ec3ee170f1b33de256febd500`
Checked declarations: SAT.B18.ForwardOnlyOr.exact_implies_forward, SAT.B18.ForwardOnlyOr.surplus_iff.
- Source record: SAT-C28-G6 (21bc427f29620691c9c2cbf0e29337260f329bf1f390c779716913250a3991dd)
- Verified portion: Local OR obstruction: every exact Boolean OR row satisfies both forward implications; their exact surplus is the single false, false, true row. A positive output in the relaxation need not have input support.
- Not established: Only the elementary single-gate obstruction underlying the ungrounded-positive-output sentence. Does not formalize a global graph, a source encoding, computational complexity, or any general decision or search procedure.

## CountHullGap.lean
SHA-256: `5472ccc235e48fe94d88dbdb4f233c214ac1eebc588ef14d001350a673fedbdf`
Checked declarations: SAT.B18.CountHullGap.full_difference_lattice, SAT.B18.CountHullGap.exact_convex_interval, SAT.B18.CountHullGap.quota_one_in_both_hulls_not_support.
- Source record: SAT-C64-G6 (970c4688f142e7621d4c5b4bd08cf799b4c2322bf7907012ccd711277de4ed34)
- Verified portion: On the fixed-total line, normalize to the red count and take the archived support {0,m,m+1}. Its integer difference span is all integers; its real convex combinations cover exactly the entire interval [0,m+1] for nonnegative m. For integral m at least two, quota one is in both sets but not in the support.
- Not established: The exact support is stipulated here, not freshly derived (see Batch 02). The earlier integral-mixture witness is not a new finding. No statement about solver behavior, computation time, matching realization, or the original local-to-global construction.
