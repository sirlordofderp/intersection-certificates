# Batch 13: SAT — scoped mathematical verification

These are verified portions of existing research, not claims that whole reports have been formalized. Names include supporting lemmas. No P=NP or general intelligence claim.

Pinned fresh Lean 4.8.0 / Mathlib b5eba595428809e96f3ed113bc7ba776c5f801ac replay; only standard axioms.
Also independently replayed unchanged on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Negative-result and elementary mathematical material, not a new solver.

## MissingMeetCorner.lean
SHA-256: `b322fe808670cf9a54d3a7bfcd3e25d9e8b11c395692f9e5f463ade71c78b2dd`
Checked declarations: SAT.B13.MissingMeetCorner.missing_corner_criterion, SAT.B13.MissingMeetCorner.no_common_meet_orientation, SAT.B13.MissingMeetCorner.auxiliary_coordinates_do_not_rescue.
- Source record: SAT-C31-G6 (ddfb0198eb77a88621a216a016d1601698d7a2a490cb4168c8466e4863e6d829)
- Verified portion: Meet-only obstruction: a two-bit square omitting one corner is closed under bitwise meet iff its missing corner is not zero. For every fixed bit orientation, some tag selects zero as the missing corner. The resulting nonclosure survives arbitrary auxiliary data with product meet, assuming the stated three-corner projection.
- Not established: Assumes the three-corner fibre; no OBDD construction, hardness reduction, runtime, or recognition algorithm. C35/G6 line 2 reuses the same obstruction on auxiliary data: cross-reference, not an additional proof or source closure. Unlike B09 CornerOrientation, this is meet-only, uses all four omitted corners, and proves the projection obstruction for arbitrary auxiliary data.

## CollapsedLabels.lean
SHA-256: `3451282031b7dc6f665be8adbbf7eaa6f1b3b6e4091ede9518001ccdf4541687`
Checked declarations: SAT.B13.CollapsedLabels.only_exception, SAT.B13.CollapsedLabels.constant_iff_context_true, SAT.B13.CollapsedLabels.no_label_readout_at_false.
- Source record: SAT-C73-G6 (5464acf5794be994aa98342a8300d66a64079f725eba39971e8484683473dd75)
- Verified portion: For one fixed Boolean context bit, the report’s prescribed two-bit AND label supports the given truth table iff that context bit is true. At false no Boolean readout of that label reproduces the table.
- Not established: Only the four-case observation-collision subclaim at a fixed context. No complexity classification, private lifts, quantified reduction, source-to-table construction, solver, or complexity gain is formalized.
