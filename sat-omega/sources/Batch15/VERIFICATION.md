# Batch 15: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## BlindTranscript.lean
SHA-256: `752c1c91f0f39236cf312a526ed6670baec216e13fbe2443f580ee75fa177827`
Checked declarations: SAT.B15.BlindTranscript.baseline_budget, SAT.B15.BlindTranscript.untouched_trace, SAT.B15.BlindTranscript.budget_leaves_alias.
- Source record: SAT-C19-G6 (687c4610d70086ce94f27ddc59d12f7d9bd8bd8871394095cf75edfeb1a830c1)
- Verified portion: For any deterministic adaptive observer with n queries, if each query can distinguish at most (p+1)d marked edges and the replies otherwise agree with baseline, fewer than m total covered positions leave a marked alternative with exactly the same final observer state. Coverage is taken along the baseline trajectory, not a fixed nonadaptive query list.
- Not established: This proves the transcript and counting implication only. The specific parity-cycle conditional-moment identities and path-length support premise are not proved here. Scope: hidden marks, oracle-only interface, deterministic fixed query budget, no explicit formula lower bound. The earlier finite-difference parity moment proof in Batch06 does not cover this adaptive transcript argument.

## SingletonAveraging.lean
SHA-256: `d6f1f566344379686c4b3fe13682a852885c2ee340263c136e848a5a88178800`
Checked declarations: SAT.B15.SingletonAveraging.exchange, SAT.B15.SingletonAveraging.pointwise_cost, SAT.B15.SingletonAveraging.half_cost.
- Source record: SAT-C54-G6 (d9b554e56b6e7f4dfd66e1eb11cfb76e76a6d4878709610b6099a1e296e973c1)
- Verified portion: For a nonempty finite uniform tape space, a success-incidence matrix with at most q+p successes per tape cannot have pointwise success at least two thirds unless 2N ≤ 3(q+p). In the half-universe case N ≤ 6q. The finite double sum is proved by induction.
- Not established: The per-tape capacity is a premise motivated by membership-only singleton transcripts, not derived from a formal adaptive oracle implementation. No arbitrary probability spaces, tight upper bound, source algorithms or complexity-class result. B05 treated the deterministic uncovered-singleton obstruction, not the finite random-tape incidence bound.
