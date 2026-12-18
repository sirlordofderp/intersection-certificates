# Batch 11: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## InducedMatchingResidual.lean
SHA-256: `19acb748d2b927beee94060eab9e4c73302ca65e73d3cdac43c714e96d01bd0d`
Checked declarations: SAT.B11.InducedMatchingResidual.single_distinguishes, SAT.B11.InducedMatchingResidual.residual_count.
- Source record: SAT-C09-G6 (8a9cf9b1f8b9d1df45777a2c0650b10bc176aa16518fdcb25e94c6e5b27fa641)
- Verified portion: On a given induced matching of n pairs modeled by opposite-side selected Boolean masks, single-endpoint continuations distinguish every pair of distinct prefix masks. Any exact deterministic midpoint state for those restricted suffix tests needs at least 2^n states.
- Not established: Works only after specializing to the stated induced matching; does not derive one from the grid or prove m/80, any-order grid bounds, search costs or algorithms.

## SinglePinBlindSpot.lean
SHA-256: `f5bde7f8994af82f4ea03d91ff3c6aaab29803e6c5a67b6afc32eeb01f7a7d18`
Checked declarations: SAT.B11.SinglePinBlindSpot.middle_edge_invisible, SAT.B11.SinglePinBlindSpot.no_adaptive_distinction.
- Source record: SAT-C20-G6 (7ce0c1127198ed65ebb6bd260a119d6318be97d0cb95bea6c16d885e874318a0)
- Verified portion: In the one-extra-pin short-arc abstraction with m>2d, edge d belongs to no inspected arc for any cut. Conditional on locality, baseline and that flipped world yield identical histories at every finite horizon for every bounded deterministic observation rule.
- Not established: The moment oracle locality and independence claims are premises here, not verified by this module. No other pin budgets, weighted controls, randomized observers, upper bounds or solver claims.

## RandomTapeBound.lean
SHA-256: `a9f8a46f75581a12e7de003d7d209020a7209544df690df6195c5f1fc6bda64a`
Checked declarations: SAT.B11.RandomTapeBound.weighted_double_count, SAT.B11.RandomTapeBound.pointwise_budget.
- Source record: SAT-C60-G6 (e06bd40041288cff774af3696e57631cdb892b5c29cc0c81e10b6237a9269b94)
- Verified portion: Weighted finite double counting of successful (tape,word) pairs. If each tape succeeds on at most s words and each word succeeds on at least k of T tickets, N*k <= T*s. Setting N=2^n is the reported finite-tape randomized midpoint-memory consequence.
- Not established: Per-tape deterministic success bound is an explicit premise already independently formalized in Batch04. No continuous random measures, operational policy, runtime bound, or claim about ordinary SAT.

## UniformOrbit.lean
SHA-256: `f9c36eddce8115d6d4ca9217d360def2d7b414329184be411b08e04b6d8d3052`
Checked declarations: SAT.B11.UniformOrbit.invariant_weight_constant, SAT.B11.UniformOrbit.normalized_weight_unique, SAT.B11.UniformOrbit.uniform_normalized.
- Source record: SAT-C76-G6 (ba14b287831b33e76c9409449289adf5365c300dc2ad1fd8e8f5f8ad622f6a72)
- Verified portion: Finite nonempty transitive orbit: invariant point weights must be constant; normalized invariant rational weights must equal 1/N, and uniform rational weights sum to one. This is the finite distributional contrast to the no-fixed-model obstruction.
- Not established: Batch02 checked deterministic transitivity and absence of a fixed model for the raw-pair family. No sampling implementation, expected cost, graph construction, or general SAT result. The abstract uniqueness lemma is supporting mathematics, not a new research claim.
