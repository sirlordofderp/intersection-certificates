# Research provenance

## SAT-Ω · 18 December 2026

Trevor Ponto and Dots developed SAT-Ω. The [first ledger](OMEGA-VERIFICATION.md) identifies the five Codex formalizations and their independent finite controls. The [eight-batch collection](sat-omega/README.md) preserves the received proof sources and three separate compatibility copies. Codex independently checked the source hashes and compiler records. The collections overlap in subject matter. Their declaration counts measure different audits.

## Coded witness recovery

The maintainer set the goal of eliminating inconclusive exits on unrestricted SAT. Codex developed the [interval argument and reader](research/CODED-TRANSPORT.md), [coverage bound](research/TRANSPORT-BARRIER.md), Lean proofs and replay as part of the investigation of witness-preserving transformations. The construction uses classical polynomial evaluation codes, binary Hadamard words and Welch–Berlekamp decoding. The notes distinguish the formal core from the written arguments and link background work on local generators. No priority or peer-review claim is made.

## Recurrence transfer and decoder example

The maintainer suggested studying a collection of theorem statements attributed to Levent. Formulations of the Skolem and positivity problems motivated the progression argument. The shared files contained proof placeholders. No claim about the underlying work, its authorship or its verification is needed for the [transfer note](research/RECURRENCE-TRANSFER.md). Codex developed the argument, formalized its finite part and prepared the implementation and checks. The CRT encoding of SAT, exponential-polynomial descriptions of recurrences, cyclotomic degrees, Boolean interpolation and Walsh restriction are established tools. The note links background sources. The [order comparison](research/RECURRENCE-BARRIER.md) reuses the project's earlier 91-variable example. Historical priority for the combination has not been established.

## Project background

The repository is maintained by [sirlordofderp](https://github.com/sirlordofderp). The maintainer directed the research question, set the standards for originality and reproducibility, and authorized publication. OpenAI Codex proposed the conjectures, worked through the proofs and counterexamples, wrote the Lean and Python sources, ran the checks, and prepared the notes. This attribution describes the discovery process. It does not imply endorsement or human peer review by OpenAI, the Lean community, or the upstream project.

The work began with samples of actual assignments preserving patterns of falsified clauses. The next stage studied trees supporting those patterns and the certificate degree that a hidden tree guarantees. The present note asks what can be learned from labelled intersection sizes alone. The separation between promised counting and recognizing the promise emerged by comparing normal equations with a nonnegative residual, then constructing parity populations indistinguishable at the preceding order. The differential tests use direct pointwise equations and explicit small populations as reference calculations.

The subsequent [consensus study](research/CUT-DEGREE.md) began with exact rational ranks of products of oriented edge-cut indicators. Matching these ranks with the sets of variables covered by a bounded number of edges suggested a missing dimension at each degree. The proof used the bit pinned by a nonzero cut. Extending that argument to hyperedge patterns led to the Exact Cover reduction and to tests of signed-equality preprocessing against full model sets.

The [SAT decision study](research/PARITY-DECISION.md) arose from asking whether independent groups of parity coordinates persist when ordinary variables are fixed. Codex constructed the masked occurrence encoding and derived its shared-variable state count, then tested the solver against exhaustive search and formalized the mathematical core. The study credits the earlier Walsh, trellis, and compilation methods it uses.

The [affine-clause investigation](research/RECIPROCAL-HULL.md) began with one missing independent representative. Codex derived a randomized witness criterion and found that OpenAI Codex and Yichuan Wang had already published the same criterion with a faster algorithm. The related local implementation is a reproduction. Work then shifted to deterministic compilation, prescribed degree parities on induced subgraphs, and a row-perturbation criterion for the directed case. The local graph classification and reduction were developed in this investigation. The notes identify prior methods, what Lean checks, and which claims await independent review. [Earlier randomized algorithm](https://airaxiv.com/papers/pdf/2611.0031/?v=1)

The directed continuation started by testing the principal-minor criterion against truth tables and colorful circuits. Seeking actual assignments on changing boundaries led to the shortest-path construction, the exact two-context span theorem, and the polynomial compiler for varying components. The selector construction reduces an arbitrary list of alternatives to a single matrix with a linear projection back to the original models. Codex developed the arguments, wrote the formal proofs, and checked the implementations against exhaustive examples. The fixed asymmetric case is still open. [Directed study and prior work](research/DIRECTED-PROBE.md) · [Graph proofs and experiments](research/PATH-PROBE.md)

## Dependencies and third-party material

Two source files reproduce the upstream project's literal and CNF semantics and their imports. They come from the pinned commit below. The local package and its mathematical claims are independent of the upstream project.

- [PEqualNP/Defs/Search.lean](PEqualNP/Defs/Search.lean) and [PEqualNP/Defs/ProofComplexity.lean](PEqualNP/Defs/ProofComplexity.lean) come from [open-goat/pequalnp-proofs at cc5bff6](https://github.com/open-goat/pequalnp-proofs/tree/cc5bff61fdb650a4ecd82694aeffa0f790a01a60/lean/PEqualNP/Defs). Their [Apache 2.0 license](third-party/pequalnp-LICENSE) is included.
- The package uses [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The transitive dependency pins are recorded in [lake-manifest.json](lake-manifest.json).

The maintainer has licensed the original contributions in this repository under the [Apache License, Version 2.0](LICENSE). The third-party sources listed above retain their original attribution and license.

## Evidence and review

Under the maintainer's research directive, Codex developed the hidden norm contraction and its coupled obstruction, implemented the solver, and compared it against the previous solver and independent truth tables. The note credits the established uses of tensor adjoints and derivations. The whole coupled self-adjoint rigidity theorem and the central fiber identity were checked in Lean. The classification of derivation outputs and the end-to-end cost analysis have written proofs open to independent review. [Norm contraction](research/NORM-CONTRACTION.md)

While investigating prescribed targets with no low-rank output combination, Codex developed a witness-preserving rank-padding reduction under the maintainer's direction. Its cross terms use a classical linearized-polynomial rank code. The note attributes this ingredient, supplies the exact target-fiber argument and states the scope of the Lean and computational checks. Historical priority for the combined reduction remains open. [High-rank padding](research/HIGH-RANK-PADDING.md)

Under the maintainer's research directive, Codex developed the collective-redundancy reduction, analyzed projections of the binary inner product, implemented guarded and product-based recovery, and constructed the positive instances used to falsify successive generalizations. The note attributes classical quadratic-form and SAT preprocessing techniques and identifies the eight Lean-checked statements. The full classification, recognition and complexity proofs are available for independent review. [Collective projection research](research/COLLECTIVE-PROJECTION.md)

Under the maintainer's direction, Codex searched signed inputs, minimized and replayed the counterexample, implemented the signed containment rescue and audited the direct bit bound. Subsumption has a long history in SAT. The note attributes that prior work and identifies the two new Lean-checked statements and the separate written cost analysis. [Signed bound audit](research/SIGNED-BOUND-AUDIT.md)

Codex developed the nested parity-coordinate recognition proof and the coordinated quadratic witness experiments under the user's research directive. The research notes distinguish the Lean-checked algebra, written complexity and completeness arguments, exhaustive comparisons, prior literature, and remaining positive instances missed by the implementation. [Affine elimination](research/AFFINE-ELIMINATION.md) · [Quadratic witnesses](research/QUADRATIC-WITNESSES.md)

Under the user's research direction, Codex developed the optimal-face specialization and the strongly connected examples, implemented the search and residual evaluator, and checked their algebra in Lean. The notes attribute the underlying affine-clause encoding, deterministic isolation ideas, and parity-counting hardness to their respective sources. The written geometry and running-time arguments remain open to independent mathematical review. [Optimal-face isolation](research/FACE-PROBE.md) · [Residual evaluation](research/WEIGHTED-EVALUATION.md)

The [verification script](verify.py) reports the axioms of public research theorems from their built Lean modules and replays the Python suites. Its [recorded local run](verification.json) includes normalized source hashes and dependency versions. [CI](https://github.com/sirlordofderp/intersection-certificates/actions/workflows/verify.yml) runs the same checks on a clean Linux runner. The mathematical note identifies the theorem statements that Lean checks. The executable algorithms and complexity analyses have separate experimental and mathematical support.

Literature pointers are given alongside the corresponding claims in the notes. Corrections, references to prior results, and independent reproductions are welcome through the repository's issues.

The [Pfaffian and local consequence study](research/PFAFFIAN-SLICES.md) began by trying to recover mixed source directions in the 35-variable obstruction. Under the maintainer's research direction, Codex instead identified the clean output equations through linearized Pfaffians, derived the matching argument, and searched small quadratic coefficient tables for counterexamples. The Pfaffian equations and bounded-degree polynomial calculus have established origins. The project contribution is the specified recognition guarantee, its application to the hidden target fiber, and the explicit padding examples and repairs. Their priority in the broader literature remains open.

Codex subsequently tested whether the unresolved dense target admitted any proper affine restriction preserving all solutions. Exhaustive evaluation gave a full-span certificate. The two-sheet selector argument and auxiliary-bit toggle proof extend that obstruction to polynomial reductions from arbitrary SAT. The [full-span note](research/FULL-SPAN-TARGET.md) describes the use of standard constructions and the limits on novelty and complexity claims.
