# Batch 16: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## FibreObstruction.lean
SHA-256: `5c6e85a746f606baab4489e3eff7dff56b25f1f3e6ea514222e663d21f453227`
Checked declarations: SAT.B16.FibreObstruction.invisible_shift_in_kernel, SAT.B16.FibreObstruction.trivial_kernel_forbids_nonzero_invisible_shift.
- Source record: SAT-C25-G6 (33f270037349fc4d4322c83a940cc14e525f82de5add87c7cd79ae8f8448f14d)
- Verified portion: For any nonempty subset of a finite bit cube supported in a single affine-readout fibre, every translation preserving that subset is invisible to the linear part. A trivial kernel rules out every nonzero such shift. The proof works for arbitrary auxiliary dimension and does not assume the support is the entire fibre.
- Not established: This is the unique-witness kernel-containment step and its injective-linear-part special case (not merely surjectivity) only. No Fourier support or coset counting bound, general dimension inequality, harder-than or unrestricted SAT claim, or algorithm is formalized. Invariance is a premise, not deduced from a Fourier description.

## TwinTriangles.lean
SHA-256: `58a5bc9a4c1f7fd886991a8f5e309e1edf42e47c564f7bcc345fcca891093b18`
Checked declarations: SAT.B16.TwinTriangles.degree_two, SAT.B16.TwinTriangles.six_edges, SAT.B16.TwinTriangles.paths_stay_in_component, SAT.B16.TwinTriangles.disconnected.
- Source record: SAT-C68-G6 (dbe0eeb9949ade514e1bdc29bcaebade8fdfbad673b1b4f23fb78bca34245671)
- Verified portion: Two disjoint triangles have degree two at all six vertices and exactly six undirected edges, yet no finite adjacent-edge walk connects the specified vertices in different triangles. This is an explicit counterexample to inferring connectivity from degree, parity and the edge count.
- Not established: Only the second, explicit disconnected graph illustration is formalized. No graph hardness proof, solver, exact-budget reduction or Hamiltonicity method. B04 covered a single four-cycle exact-budget example, not connectivity.
