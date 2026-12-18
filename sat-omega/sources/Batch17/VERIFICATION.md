# Batch 17: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## BidirectedCover.lean
SHA-256: `046dd38d74e12a6667ef73361c47afbbecb662fceb8d33f50c0bc85b69122925`
Checked declarations: SAT.B17.BidirectedCover.edge_forces_return, SAT.B17.BidirectedCover.retained_acyclic_iff_cover.
- Source record: SAT-C27-G6 (10f85e80e9a4e65afdba894f0f007f192573538b08ead4c8b401d0c9d3f2eaa6)
- Verified portion: Graph-only obstruction: in a symmetric edge relation, an uncovered edge gives a two-step oriented return; the induced bidirected remainder has no nonempty return walk exactly when the removed vertices cover every undirected edge.
- Not established: Only the graph-theoretic obstruction in the stated bidirected subgraph is checked. Symmetry is necessary. No reduction, optimal core algorithm, complexity classification, SAT method, or complexity bound for other representations is formalized.

## TernaryHole.lean
SHA-256: `1c9265cca26b6075fdd7a2685aa65b8f03e6a38e27ea893e6bac82aaceb9743b`
Checked declarations: SAT.B17.TernaryHole.full_binary_projections, SAT.B17.TernaryHole.missing_triple_survives, SAT.B17.TernaryHole.no_pairwise_presentation.
- Source record: SAT-C55-G6 (8095e09f1d8eed929724bbe9626087540f97da41b767bffe4d41412908d25a44)
- Verified portion: For the seven nonzero Boolean triples every binary projection is full, but 000 is excluded; no conjunction of three pairwise predicates on the original coordinates defines that relation.
- Not established: Only the seven-row categorical counterexample in C55/G6 line 11; no new result on SAT complexity, witness construction, general encodings with auxiliary variables, or other C55 claims.
