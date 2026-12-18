# SAT-Ω · first formal proof ledger

Trevor Ponto and Dots developed the SAT-Ω research. Codex subsequently formalized these statements in Lean 4.36.0 and wrote the local independent tests. The C01–C80 cumulative archive records 480 report anchors, with no new Lean audit at handoff. Those historical classifications remain unchanged. Here each claim is tied to the declaration that now checks it.

## C76 G3 · private linear variables

[OmegaProjection](research/OmegaProjection.lean) proves the pointwise first-active-row rule. Once the other variables are fixed, an active coefficient forces the eliminated bit. If every coefficient is zero, any bit works provided the remaining equations are consistent. Substitution must check every row, including inactive contradictions. The composition theorem assumes the next decoder preserves feasibility.

[OmegaLinear](research/OmegaLinear.lean) proves the recursive procedure itself. For any nonnegative n and finite list of binary linear equations, there exists a satisfying length-n word exactly when the computed length-n word passes all equations. A short row has implicit trailing zeros. Coefficients past the declared variables multiply zero. The implementation pivots on the first active row, XORs its tail and right side into all active rows, then recovers each removed bit in reverse. Theorems linear, substitution, forced, eliminate, length and exact_recovery cover the algebra, completeness and witness reconstruction.

This applies independently at each fixed outer input. For a specified matrix with m rows and n columns the dense list algorithm takes O((m+1)(n+1)²) Boolean and list operations for rows of length at most n, by summing the tail lengths across eliminations. This is a written operation estimate. Symbolic circuit construction, complete bit costs and selection of outer inputs remain separate obligations. An arbitrary signed clause can require an odd number of private selectors with each selector allowed only on a true literal. Exposing the outer residual still allows SAT.

## C79 G1 and C80 G1 · actual compatible charts

[OmegaCharts](research/OmegaCharts.lean) proves that necessary filters preserve all models, even when a filter is justified only within the current domain. Each private block has its own witness slot. A single common point and an actual chart for each block give a concrete simultaneous assignment via lift_point. Under full coverage, covered_iff relates model existence to nonemptiness of the retained domain. Its existential direction uses choice. Executable chart selection still has to be provided. A complete outer approximation disjoint from a retained domain gives a refutation.

The theorems hull_full and joint_failure verify the four-puncture example. Each block permits every binary pair except its own missing point. Its affine hull is full because the XOR of the three remaining points restores the fourth. Removing any block allows a witness. Keeping all four excludes every point. The general interface requires truthful coverage, block independence and sound charts. Extraction from source equations, the dimension bound and efficient coverage tests are outside these proofs.

## C61 G3, C68 G3 and C80 G3 · repair

[OmegaRepair](research/OmegaRepair.lean) proves preservation by sequential single-coordinate repairs using the current assignment and a fixed retained predicate per coordinate. The stale example checks both serial orders and shows the simultaneous stale read can violate the relation. The joint theorem is sufficient when local contexts cover the source and local outputs agree with the simultaneous policy. It assumes those checks succeed. It does not construct a policy or verify the proposed 2-SAT compiler.

## C80 G6 · width obstruction

[OmegaKeys](research/OmegaKeys.lean) models the cut after the first clause of the two-clause mixed-word formula. With one occurrence per variable consumed by the first stream and the second stream grouped by variable, at most one variable has no pending occurrence. For k+1 variables the theorem patterns injects all k-bit words into distinct pending patterns with mixed completions. This proves at least 2ᵏ patterns by explicit witnesses. The separate theorem key_injective shows when a score-based merge also has to distinguish them. It assumes zero completions, separation by crossing completions, and suffix-independent score differences for equal keys. Connecting the shipped implementation to those conditions remains a written argument. The mixed-word formula itself is easy.

## Independent finite tests and evidence

Run `python -B research/check_omega.py` for the [recorded output](research/omega-experiments.json). The checker compares a separate bit-mask implementation with direct enumeration of 65,536 three-variable four-row systems. It also checks every ordered tuple of four subsets of the binary plane, another 65,536 inputs. It reports 14,311 checked lifts, 50,601 correct contradictions, and 624 declines. The declines include 600 satisfiable and 24 unsatisfiable cases. **OUTSIDE carries no decision.**

Run `python -B verify.py` for the complete repository replay. The [verification record](verification.json) combines the initial full build and 48 replays with subsequent targeted builds and axiom checks for OmegaLinear, OmegaRepair and OmegaKeys. The 22 new audited declarations include supporting lemmas. They carry no claim of unrestricted SAT, external peer review or historical priority.
