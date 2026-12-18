# Batch 10: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. This is negative-result and elementary mathematical material, not a new solver.

## IncidenceCut.lean
SHA-256: `daeaf0e8157be49d59eb31cfbde5dfd5dc9cef805fceaef3b70947fd79463670`
Checked declarations: SAT.B10.IncidenceCut.two_sides, SAT.B10.IncidenceCut.intersection_of_coordinate_spaces, SAT.B10.IncidenceCut.shared_coordinate_count.
- Source record: SAT-C07-G6 (45f77f2af7286b5abd215909bfe277caafffee69587537f873e5b9b22bfe25cf)
- Verified portion: For any endpoint map and fixed Boolean vertex cut, the intersection of the two coordinate-support spaces over incident edges is precisely the coordinate-support space on crossing edges. Finite shared-coordinate count equals cut cardinality.
- Not established: No dimension/rank API, local essential parity basis minimality, global permutation optimization, complexity classification or algorithm.

## OverlappingChoices.lean
SHA-256: `93187f1b35b768f6aeb584d09911271c490ed76bcf617f8a6a063877b66fcee5`
Checked declarations: SAT.B10.OverlappingChoices.choices, SAT.B10.OverlappingChoices.terminal, SAT.B10.OverlappingChoices.unequal_terminal_sizes.
- Source record: SAT-C14-G6 (df676e63c4985f6105234c2e8c50aa7d2aeff66127b102b53b2ec161d28d09e3)
- Verified portion: In the supplied kernel mask family with two leading bits and common nonempty tail, exactly three nonzero masks are admitted and no two have disjoint support. For tail length n+2 the shorter terminal choice has size 2 and the other two have size n+3.
- Not established: Kernel-mask obstruction only, conditional on the given kernel. Does not formalize the quadratic syntactic construction, safe elimination certificate, alternate change of representation, or any solver.

## PairProjection.lean
SHA-256: `57a6cf72be371dd58f9559fe5435a4150dfc4e905bee2ec270d028a5e72d1add`
Checked declarations: SAT.B10.PairProjection.missing_corner, SAT.B10.PairProjection.uncovered_edge_fibre.
- Source record: SAT-C04-G6 (9db0cd7f8c8bab36805cb08084d57177eb29c6d7873570dbcf8eff9d86373030)
- Verified portion: For the projection of a sound affine Boolean relation on an edge, abstracted by ternary XOR closure and exclusion of 00, if neither coordinate is permanently 1 the projection is exactly {01,10}. In particular adding 11 would force the excluded corner 00.
- Not established: The graph component argument, codimension bound, vertex-cover equality and complexity classification are not formalized; no construction or solving procedure.

## GraphCount.lean
SHA-256: `13fc14e461998afbbf6045e9c26a64e200cf2d2e30ee46eeac4b713a2229497d`
Checked declarations: SAT.B10.GraphCount.same_graph_iff, SAT.B10.GraphCount.basis_images_count, SAT.B10.GraphCount.distinct_image_graphs.
- Source record: SAT-C70-G6 (b95ecb5133917cd79cdcb8cfe2db56230ea0cd95f8801c3e10f1b20e52dd4a37)
- Verified portion: The graph of the table of basis images identifies the full table. With k basis inputs, k Boolean output coordinates, there are exactly 2^(k*k) possible tables with pairwise distinct graphs.
- Not established: Elementary counting and separation step only. No formalization of linear extension, reachability of tables as interface subspaces, private paths, matroid properties, or any solver or time bound.

## LayerRigidity.lean
SHA-256: `46b819b6623c15ca513345b16d2276a527e6d2d066655bdb7a08d20274455926`
Checked declarations: SAT.B10.LayerRigidity.constant_layer, SAT.B10.LayerRigidity.no_constant_product, SAT.B10.LayerRigidity.no_fallback.
- Source record: SAT-C48-G6 (974294c88032716545efbc3a1112f1523f7712088d46b02ee166f9ac780837d9)
- Verified portion: A single Boolean output whose two layers differ by a fixed bit and whose first layer is zero must be constant on its second layer. No such second layer equals the product of two independent Boolean inputs on all four combinations.
- Not established: The constant layer difference is an explicit hypothesis satisfied by affine forms; no proof of circuit encodings, search, polynomial hierarchy results, or complete report. Prior C48 module addressed the separate opposing-pins example (line 11), not this claim.

## TriangleOrders.lean
SHA-256: `f538bed330e615e1d67705a163e9ed6a8818d30fa6a789c04077f5db93f69cf8`
Checked declarations: SAT.B10.TriangleOrders.no_cycle, SAT.B10.TriangleOrders.all_acyclic, SAT.B10.TriangleOrders.aligned.
- Source record: SAT-C53-G6 (9dc3e7803db2ab6fe9442333cdc2f155bc082185b3a25ccb59d722512256df76)
- Verified portion: For three distinct ranks among three positions, the comparison signs around a triangle are realizable precisely when they are not all equal. For the two aligned rows plus a distinct anchor, a minimum choosing the two non-anchor coordinates from different rows is excluded.
- Not established: Finite orientation and crossed-row obstruction only; choices encode the two coordinate comparisons in the order of the listed rows. No clause construction, reduction, algorithm, hardness or end-to-end result.
