# Batch 14: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## CubicInverseCorner.lean
SHA-256: `6b902a776d4d1fbe4fb8c6dc2c0e3930b84a4be0dd3f2309d48ac055fe5de8df`
Checked declarations: SAT.B14.CubicInverseCorner.forced_corner, SAT.B14.CubicInverseCorner.quadratic_cannot_match, SAT.B14.CubicInverseCorner.no_quadratic_inverse_corner.
- Source record: SAT-C16-G6 (249869fe1abd9a45d4b7b2c638790cc454f11f0b3fdbcec25b669b0a52297218)
- Verified portion: In the fixed four-coordinate unitriangular chain with right-hand side the last unit vector, every feasible last inverse column has first entry a·b·c. No squarefree F₂ polynomial of total degree at most two in these three Boolean parameters can represent that entry on all eight settings.
- Not established: Only the four-coordinate degree-two counterexample in the archived chain. The relation is the simplified last-column row equations, not an implemented matrix inverter. No arbitrary-dimension or arbitrary-degree theorem, nilpotence proof, circuit synthesis, time bound or algorithm. B05 covered only the different rectangular residual counterexample in the same paragraph.

## FibreChecks.lean
SHA-256: `89aa1f5ef0044895f3f5c22fb0b37fdb6352f42022e0a27e10ffa58328831bd5`
Checked declarations: SAT.B14.FibreChecks.flip_twice, SAT.B14.FibreChecks.identity_inverse_iff, SAT.B14.FibreChecks.collision_on_true, SAT.B14.FibreChecks.erase_injective_iff.
- Source record: SAT-C78-G6 (4a48a5807a2dbbf4af8616ba7d783acb1a2a3932ad6792a1717cab8e4010b67c)
- Verified portion: For a given context-indexed Boolean flag, bit-flipping on flagged fibres is an involution; the proposed identity inverse works iff all flags are false. Erasure on flagged fibres is injective iff all flags are false, with an explicit colliding pair at every true flag.
- Not established: Only the extensional table statements. No complexity class, completeness or hardness reduction, encoding, SAT algorithm, verification speedup, efficiency or cryptographic result is formalized.
