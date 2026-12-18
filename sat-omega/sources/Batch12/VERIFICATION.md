# Batch 12: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## IdempotenceNotPreservation.lean
SHA-256: `427de6424c19a88e773e4929ddc10048e6fead6ea3c343533bdbc620a95dbe64`
Checked declarations: SAT.B12.IdempotenceNotPreservation.idempotent, SAT.B12.IdempotenceNotPreservation.diagonal_preservation_iff, SAT.B12.IdempotenceNotPreservation.concrete_counterexample.
- Source record: SAT-C39-G6 (9ea10a9992e3afe7c766d5e1806947674a882a8c94d5ed303ca97d9b84393b5c)
- Verified portion: For the two Boolean state registers with fixed flags p,q, one update is idempotent. It preserves the diagonal exactly when p implies q. With p=true and q=false the diagonal state (true,true) is sent off-diagonal.
- Not established: No reduction, complexity classification, circuit size, sparse polynomial bound, runtime bound, or procedure. Only a fixed-flag state-transition obstruction.

## UnaskedSingleton.lean
SHA-256: `15edd845c429acda66ad04792b21a85f05be65fb9b32b6d52f047d2cd785dba0`
Checked declarations: SAT.B12.UnaskedSingleton.indistinguishable_iff_unasked, SAT.B12.UnaskedSingleton.all_candidates_needed.
- Source record: SAT-C01-G6 (4e70317fb9f1e814a0faff82adf936f43744d499caea91c66786b20a40409ae4)
- Verified portion: Conditional observation obstruction: on an all-negative query transcript the all-empty oracle agrees with a singleton response exactly when its point was unqueried. Distinguishing every possible singleton requires querying every allowed point on that transcript.
- Not established: Abstract black-box responses only. No model of computational cost or oracle implementation; no result about explicit formula input, decoding, or SAT algorithms.

## IntervalHoles.lean
SHA-256: `f07d8ae5a1bb996b1da10c53024570a4e70ec79fa0d8d3bd9cc659562c04ab4e`
Checked declarations: SAT.B12.IntervalHoles.exact_missing, SAT.B12.IntervalHoles.arbitrarily_many_missing.
- Source record: SAT-C63-G6 (98323871c24ba2bce862d786acc4ca5ea81e98bbc259f346310cda29f0eee97f)
- Verified portion: For a >= 2, the four marked integers 0,a,a+1,2a+1 omit exactly 2a-2 integers from the ambient interval. Consequently the omitted count is unbounded in the parameter.
- Not established: Starts at the already recorded four-point arithmetic image. No matching-to-image reduction, algorithm, solver, or representation-search claim is added.
