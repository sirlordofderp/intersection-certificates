# SAT-Ω · Boolean proof library

Trevor Ponto and Dots developed this research. Dots supplied the batch formalizations. Codex checked the SAT routing, source digests and Lean replay separately. This edition covers Batches 01–18 through 18 December 2026.

[Research overview](../README.md) · [Earlier five-module ledger](../OMEGA-VERIFICATION.md) · [Report catalog](reports.csv) · [Source map](sources.csv) · [Declaration audits](audit.json)

## What does an exact record preserve?

Take two Boolean pairs. The first allows 00 or 11. The second allows 01 or 10. Inspect either coordinate alone and both allow either value. Now choose one pair from each group and require them to differ in both coordinates. The only pair differing in both coordinates from 00 is 11, and vice versa. Neither is in the second group. [CoupledPairs](sources/Batch07/track6/CoupledPairs.lean) checks this example. The distinction matters whenever separate summaries stand in for a common witness.

A second question is whether two repairs that work separately will still work together. [ContextualRepair](sources/Batch03/track6/ContextualRepair.lean) studies a serial update that reads the current state. The example with stale reads shows how the guarantee can fail. The preservation result assumes suitable repairs have already been supplied.

In [RectangularResidual](sources/Batch05/track5/RectangularResidual.lean), a map sends one bit to a pair with second coordinate zero. Reading the first coordinate recovers every original input. Yet the pair 01 has no preimage. Recovering a known input and certifying that a proposed output is possible are distinct requirements.

These are restricted results. None settles P versus NP. The general problem of deciding arbitrary formulas and returning an original witness within a fixed polynomial total cost remains open.

## Independent finite checks

The [separate experiment](../research/check_omega.py) compared the linear procedure against direct enumeration on 65,536 small systems. A second control examined 65,536 ordered inputs on a binary plane. The [recorded results](../research/omega-experiments.json) distinguish three outcomes.

| Outcome on the plane | Inputs | Meaning |
|---|---:|---|
| SAT | 14,311 | A checked witness was found |
| UNSAT | 50,601 | A contradiction was confirmed |
| OUTSIDE | 624 | The method declined to decide |

Direct enumeration found 600 satisfiable and 24 unsatisfiable cases among those 624. Treating a decline as either answer would introduce errors. These counts describe the finite fixtures only.

## Reading the record

The [catalog](reports.csv) contains the 480 historical titles and SHA-256 digests for C01–C80, with six track reports per cycle. It indexes the original reports. Titles record the questions and claims at the time. The [source map](sources.csv) identifies the actual report used for each module. Some tracks have a separate full report whose digest differs from the short record. A module checks only the listed statements and assumptions.

The track numbers in the source folders refer to formalization assignments. The G numbers below refer to the original research tracks. SAT work retains original namespaces, including GSD where the source used it. The totals here count SAT modules only.

## The 69 modules

The 259 named checks include supporting lemmas. Batch 05 supplied three compatibility files for Lean 4.36.0. Two correspond to Batch 04 originals and one to Batch 05. They cover the same 14 names as their originals. Select a module for its original source or the adjacent version link for its compatibility copy.

| Batch | Research | Lean source | Names | Checked scope |
|---|---|---|---:|---|
| 01 | C08/G6 | [Midpoint](sources/Batch01/track5/Midpoint.lean) | 3 | Midpoint memory bounds for deterministic equality tests. |
| 01 | C46/G6, C48/G6 | [NegativeInterfaces](sources/Batch01/track5/NegativeInterfaces.lean) | 11 | Separate reads, projections and repairs can each pass while the joint requirement fails. |
| 01 | C02/G6 | [SwapObstruction](sources/Batch01/track5/SwapObstruction.lean) | 8 | A symmetry of a two-clause example preserves the models while preventing an invariant singleton. |
| 01 | C75/G5 | [Isolation](sources/Batch01/track6/Isolation.lean) | 3 | Coverage and isolation for the declared family of matching representations. |
| 01 | C75/G5 | [Signing](sources/Batch01/track6/Signing.lean) | 4 | The signing obstruction for complete bipartite graphs of order at least three. |
| 02 | C52/G6 | [LocalCharges](sources/Batch02/track5/LocalCharges.lean) | 7 | The charged four-factor example passes all proper subinstances. |
| 02 | C49/G6 | [PartialCoherence](sources/Batch02/track5/PartialCoherence.lean) | 6 | Restricted consistency tests can miss a repair even when a coherent trace exists. |
| 02 | C76/G6 | [EquivariantChoice](sources/Batch02/track6/EquivariantChoice.lean) | 6 | A transitive symmetry rules out a fixed choice of one model in the stated family. |
| 02 | C69/G6 | [OwnerLanguages](sources/Batch02/track6/OwnerLanguages.lean) | 4 | Different suffix languages force separate exact records. |
| 02 | C64/G6 | [SharedCatalogue](sources/Batch02/track6/SharedCatalogue.lean) | 4 | A shared choice changes which counts can actually occur. |
| 03 | C61/G3 | [ContextualRepair](sources/Batch03/track6/ContextualRepair.lean) | 3 | Preservation under the specified fresh serial repairs and failure under stale reads. |
| 04 | C12/G6 | [CycleDescentBarrier](sources/Batch04/track5/CycleDescentBarrier.lean) | 7 | An edge-charge bound for cyclic Boolean walks. |
| 04 | C11/G6 | [OrderRetractions](sources/Batch04/track5/OrderRetractions.lean) · [4.36](sources/Batch05/modern_sat_overlays/OrderRetractions.lean) | 2 | Existence of monotone retractions for the stated lattice embedding. |
| 04 | C23/G6 | [ParityShadows](sources/Batch04/track5/ParityShadows.lean) · [4.36](sources/Batch05/modern_sat_overlays/ParityShadows.lean) | 6 | Opposite parity can agree on the selected visible coordinates. |
| 04 | C71/G6 | [BranchWork](sources/Batch04/track6/BranchWork.lean) | 3 | Leaf counts and conditional work accounting on a binary tree. |
| 04 | C60/G6 | [DelayedCopy](sources/Batch04/track6/DelayedCopy.lean) | 3 | A state-count lower bound for perfect delayed copying. |
| 04 | C68/G6 | [FourCycleBudget](sources/Batch04/track6/FourCycleBudget.lean) | 3 | The distinction between exact and upper budgets on a four-cycle. |
| 05 | C13/G6 | [PrefixImpact](sources/Batch05/track5/PrefixImpact.lean) | 3 | The cost of changing one cell in a prefix-AND example. |
| 05 | C16/G6 | [RectangularResidual](sources/Batch05/track5/RectangularResidual.lean) | 4 | A left inverse alone gives no guarantee of a preimage for every target. |
| 05 | C36/G6 | [TaggedTranslation](sources/Batch05/track5/TaggedTranslation.lean) | 3 | Equal sizes and trivial periods can still leave two tags unrelated by translation. |
| 05 | C54/G6, C63/G6, C72/G6 | [NegativeCertificates](sources/Batch05/track6/NegativeCertificates.lean) · [4.36](sources/Batch05/modern_sat_overlays/NegativeCertificates.lean) | 6 | Three obstructions involving negative queries, count gaps and affine tests. |
| 06 | C22/G6 | [FanoShadows](sources/Batch06/track5/FanoShadows.lean) | 3 | Incidence and projection checks for the seven-point example. |
| 06 | C18/G6 | [ParityMoments](sources/Batch06/track5/ParityMoments.lean) | 7 | Differences in the unnormalised sums for two parity classes. |
| 06 | C74/G6 | [CountProjections](sources/Batch06/track6/CountProjections.lean) | 4 | Conditions on a count penalty and the limits of separate projections. |
| 06 | C47/G6 | [FrontierLayer](sources/Batch06/track6/FrontierLayer.lean) | 5 | Containment among one-hot suffix languages. |
| 06 | C42/G6 | [ProvenancePairs](sources/Batch06/track6/ProvenancePairs.lean) | 4 | The role of paired premise support in a Horn example. |
| 07 | C21/G6 | [EditInvariant](sources/Batch07/track5/EditInvariant.lean) | 3 | An invariant under finite sequences of two specified retractions. |
| 07 | C34/G6 | [GuardedChain](sources/Batch07/track5/GuardedChain.lean) | 3 | Endpoint constraints in a guarded chain of implications. |
| 07 | C15/G6 | [NonjointPencil](sources/Batch07/track5/NonjointPencil.lean) | 4 | The difference between individual and joint tests of Boolean maps. |
| 07 | C67/G6 | [CoupledPairs](sources/Batch07/track6/CoupledPairs.lean) | 3 | Diagonal and off-diagonal pairs have full individual projections and no common pair. |
| 07 | C66/G6 | [CrossingRecords](sources/Batch07/track6/CrossingRecords.lean) | 4 | The record needed at a specified cut with crossing edges. |
| 07 | C79/G6 | [SingletonProduct](sources/Batch07/track6/SingletonProduct.lean) | 7 | A finite lookup table with different preimage sizes. |
| 08 | C03/G6 | [DroppedSection](sources/Batch08/track5/DroppedSection.lean) | 4 | An attainable output can disappear in a fixed section. |
| 08 | C30/G6 | [K4LocalGlue](sources/Batch08/track5/K4LocalGlue.lean) | 3 | Local one-hot assignments and their edge distributions. |
| 08 | C17/G6 | [QuadraticGuard](sources/Batch08/track5/QuadraticGuard.lean) | 5 | Restrictions on squarefree quadratic Boolean polynomials in three variables. |
| 08 | C45/G6 | [Countdown](sources/Batch08/track6/Countdown.lean) | 6 | A decreasing rank and explicit counts for one transition system. |
| 08 | C62/G6 | [ExposureParity](sources/Batch08/track6/ExposureParity.lean) | 4 | A parity constraint from the specified matching bijection. |
| 08 | C43/G6 | [WideExclusions](sources/Batch08/track6/WideExclusions.lean) | 3 | Counting pin patterns for a single exclusion. |

| 09 | C06/G6 | [CornerOrientation](sources/Batch09/track5/CornerOrientation.lean) | 4 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 09 | C38/G6 | [CutBudget](sources/Batch09/track5/CutBudget.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 09 | C05/G6 | [TagJoin](sources/Batch09/track5/TagJoin.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 09 | C44/G6 | [CanonicalLift](sources/Batch09/track6/CanonicalLift.lean) | 4 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 09 | C75/G6 | [DoubleIncidence](sources/Batch09/track6/DoubleIncidence.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 09 | C77/G6 | [FibreTable](sources/Batch09/track6/FibreTable.lean) | 4 | Scoped mathematical result; see [batch verification](sources/Batch09/VERIFICATION.md). |
| 10 | C07/G6 | [IncidenceCut](sources/Batch10/track5/IncidenceCut.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 10 | C14/G6 | [OverlappingChoices](sources/Batch10/track5/OverlappingChoices.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 10 | C04/G6 | [PairProjection](sources/Batch10/track5/PairProjection.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 10 | C70/G6 | [GraphCount](sources/Batch10/track6/GraphCount.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 10 | C48/G6 | [LayerRigidity](sources/Batch10/track6/LayerRigidity.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 10 | C53/G6 | [TriangleOrders](sources/Batch10/track6/TriangleOrders.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch10/VERIFICATION.md). |
| 11 | C09/G6 | [InducedMatchingResidual](sources/Batch11/track5/InducedMatchingResidual.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch11/VERIFICATION.md). |
| 11 | C20/G6 | [SinglePinBlindSpot](sources/Batch11/track5/SinglePinBlindSpot.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch11/VERIFICATION.md). |
| 11 | C60/G6 | [RandomTapeBound](sources/Batch11/track6/RandomTapeBound.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch11/VERIFICATION.md). |
| 11 | C76/G6 | [UniformOrbit](sources/Batch11/track6/UniformOrbit.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch11/VERIFICATION.md). |
| 12 | C39/G6 | [IdempotenceNotPreservation](sources/Batch12/track5/IdempotenceNotPreservation.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch12/VERIFICATION.md). |
| 12 | C01/G6 | [UnaskedSingleton](sources/Batch12/track5/UnaskedSingleton.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch12/VERIFICATION.md). |
| 12 | C63/G6 | [IntervalHoles](sources/Batch12/track6/IntervalHoles.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch12/VERIFICATION.md). |
| 13 | C31/G6 | [MissingMeetCorner](sources/Batch13/track5/MissingMeetCorner.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch13/VERIFICATION.md). |
| 13 | C73/G6 | [CollapsedLabels](sources/Batch13/track6/CollapsedLabels.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch13/VERIFICATION.md). |

| 14 | C16/G6 | [CubicInverseCorner](sources/Batch14/track5/CubicInverseCorner.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch14/VERIFICATION.md). |
| 14 | C78/G6 | [FibreChecks](sources/Batch14/track6/FibreChecks.lean) | 4 | Scoped mathematical result; see [batch verification](sources/Batch14/VERIFICATION.md). |

| 15 | C19/G6 | [BlindTranscript](sources/Batch15/track5/BlindTranscript.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch15/VERIFICATION.md). |
| 15 | C54/G6 | [SingletonAveraging](sources/Batch15/track6/SingletonAveraging.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch15/VERIFICATION.md). |

| 16 | C25/G6 | [FibreObstruction](sources/Batch16/track5/FibreObstruction.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch16/VERIFICATION.md). |
| 16 | C68/G6 | [TwinTriangles](sources/Batch16/track6/TwinTriangles.lean) | 4 | Scoped mathematical result; see [batch verification](sources/Batch16/VERIFICATION.md). |

| 17 | C27/G6 | [BidirectedCover](sources/Batch17/track5/BidirectedCover.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch17/VERIFICATION.md). |
| 17 | C55/G6 | [TernaryHole](sources/Batch17/track6/TernaryHole.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch17/VERIFICATION.md). |

| 18 | C28/G6 | [ForwardOnlyOr](sources/Batch18/track5/ForwardOnlyOr.lean) | 2 | Scoped mathematical result; see [batch verification](sources/Batch18/VERIFICATION.md). |
| 18 | C64/G6 | [CountHullGap](sources/Batch18/track6/CountHullGap.lean) | 3 | Scoped mathematical result; see [batch verification](sources/Batch18/VERIFICATION.md). |

## Reproduce the checks

The repository's main verification command covers the earlier development. This library uses an isolated runner so the original sources and compatibility files can coexist. Python 3.10 or newer suffices for the integrity check. Run from the repository root.

~~~sh
python sat-omega/check.py
~~~

For a fresh replay with the repository toolchain, prepare Mathlib using the pinned Lake manifest. On a clean checkout fetch the cache first.

~~~sh
lake exe cache get
lake env python sat-omega/check.py --replay 4.36.0
~~~

For historical replay, start in a separate prepared Mathlib checkout at commit b5eba595428809e96f3ed113bc7ba776c5f801ac with Lean 4.8.0. Supply the absolute path to this checkout's script.

~~~sh
lake env python /path/to/intersection-certificates/sat-omega/check.py --replay 4.8.0
~~~

The runner checks byte hashes before compilation and appends the named axiom checks to temporary copies. The [audit file](audit.json) records both Mathlib revisions and the expected dependencies for each declaration. The dependency sets differ for 64 of the 259 names between versions. Only propext, Classical.choice and Quot.sound appear. Use the version-specific record for comparisons. Replaying both versions counts each name once.
