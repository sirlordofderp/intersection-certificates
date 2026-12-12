# Intersection certificates and affine SAT

## Current operating belief

**We can construct one affine formula that supplies a witness for every target of a hidden family of quadratic maps. Yet prescribing one input bit can encode all of SAT.** In suitable coordinates the equations are $x_i y_i+(Ay)_i+Q_i(x)=t_i$. The algorithm finds a right inverse from the mixed coefficients, even with dense coupling and arbitrary quadratic $Q_i$. Its written bit bound is $O((n+m+2)^{18})$ for $n=2m$ inputs and $m$ outputs. The extra-bit reduction works even with the inverse supplied. It also gives an explicit family of coordinate flats where each individual inversion is easy, but choosing a flat that meets the bit test is NP-complete. [Theorems, recovery, single-bit reduction and Lean scope](research/PAIRED-SECTION.md)

**A change of representation can beat every binary grouping of the same equations.** We constructed systems of $M=4^s$ three-parity tests where every tree of exact joins needs an intermediate Walsh row with at least $2^{\sqrt M/2}$ terms, even if it can use multiple rows and choose the polarity. A separate algorithm recognizes hidden quadratic equations in those same tests, counts solutions and recovers a witness in polynomial time on the single-bank family. The 109-input example reduces to two inputs and one equation and has $2^{44}$ solutions. The lower bound concerns a specific message format. The tree argument is a written proof using a sparsity lemma checked in Lean. [Precise model, proofs and tests](research/COLLECTIVE-JOIN.md)

**The current profile solver takes $O((L+2)^{20})$ bit operations to return a checked model, a contradiction, or `OUTSIDE`.** Joint projection now resolves the 24-bit cyclic overlap where [single-factor projection](research/FIBRE-PROJECTION.md) stalled. It retains a basis of parity sums and reconstructs an original witness. A sufficient condition is a small intersection between the parity spaces of the processed and remaining factors in the supplied order. The exponent is a written three-outcome bound. [Algorithm and cost](research/COLLECTIVE-JOIN.md#1-keeping-more-than-one-row)

**The open problem is to keep a globally feasible witness while simplifying arbitrary simultaneous conditions.** Hidden pairs resolve one family with no constant-derivative direction and no affine combination of equations. Appending one independent quadratic equation already gives an SAT-hard family with those same features. The dense 24-input, 18-output target remains unresolved by these rules. It is distinct from the solved cycle and the 24-input, 12-output paired example. [Stable cores](research/COLLECTIVE-JOIN.md#5-bit-costs-and-what-remains) · [Exact test for future selection rules](research/PAIRED-SECTION.md#a-complete-family-of-easily-invertible-regions)

**We can also decide a prescribed output even when it has growing algebraic degree.** For binary linear systems whose switches split into ordered, locally invertible groups of logarithmic size, a basis of actual partial assignments suffices to decide the test and recover a witness. This resolves a 66-variable signed example on which the previous block rule has no legal first move. [Theorems, implementations and signed counterexamples](research/SWITCHED-PROBES.md)

**The open problem can already be posed with two binary registers.** We give a linear-size construction taking any signed CNF to a sequence of two-register updates with one output bit. Each occurrence flag is read just twice. All-invertible updates admit polynomial decision and recovery even with arbitrary repetitions. Certain nested repetitions also admit polynomial decision with singular updates. Coordinating many shared choices across transitions that erase state is sufficient to solve arbitrary SAT on the compiled tapes. [Reduction and exact decision classes](research/SWITCHED-PROBES.md#two-uses-of-a-control-can-already-encode-arbitrary-sat)

**We are looking for a polynomial-time transformation that simplifies the original logical constraints while preserving a recoverable witness.** The latest reduction encodes arbitrary SAT so that either value of every nonzero parity is safe, yet no affine map can move all models to that side while fixing the models already there. An explicit degree-three map achieves the repair in polynomial time and preserves the decoded source assignment. A second encoding forces any repair that actually moves a model to change a growing number of bits. Fixing nine of every ten bits in the first encoding can still leave the original SAT instance in full. These examples guide the search toward nonlinear transformations that act globally and simplify the underlying choices. [Separation theorems, preprocessing bound and experiments](research/PARITY-RETRACTIONS.md)

**A second route is to construct Boolean moments from the signed formula efficiently.** A moment records the expected product of a chosen set of spins. If the clause-failure expectations vanish, the normalized moment matrix through degree $d\ge2$ is positive semidefinite, and its rank is below $2^d$, we can recover a genuine satisfying assignment. The extractor queries a polynomial number of moments in the number of variables, depth and rank. This permits polynomial rank at logarithmic depth. Constructing a polynomial-time oracle with these guarantees on every satisfiable input remains open. [Recovery theorem, implementation, costs and verification scope](research/BOOLEAN-FLAT.md)

**Why rank and depth must be considered together.** For each fixed level there are NP-hard signed SAT instances supplied with mutually consistent local distributions and positive semidefinite moment matrices of constant rank for that level. On positive instances in the reduction, treating all perfectly correlated copies as equal loses every model. One explicit construction uses spin correlations of rank ten and consistent tables on every four variables. A separate exact Gram test now resolves the previous 100-variable counting obstruction directly from its signed clauses. [Fixed-order hardness proof](research/FIXED-ORDER-TRANSFER.md) · [Rank-ten construction and counting solver](research/SPIN-GRAM.md)

The preceding work constructed witness-preserving local selectors, projected signed constraints to compatible 2-SAT covers, and learned all parity relations between the projected failures. These provide complementary methods when a moment description is unavailable. [Selectors](research/LOCAL-SELECTORS.md) · [2-SAT covers](research/TAIL-COVERS.md) · [Global failure relations](research/JOINT-FAILURES.md)

**The separate signed-CNF solver that compiles to quadratic constraints takes $O((L+2)^{29})$ bit operations to return one of three answers.** Here $L$ is the bit length of the original formula. `SAT` comes with a satisfying assignment checked against that formula. `UNSAT` establishes that no assignment satisfies it. `OUTSIDE` means the procedure finished with the question unresolved. The bound includes compilation, unsuccessful attempts, and witness recovery and checking when applicable. It comes from a written worst-case cost analysis. Lean verifies the individual mathematical results identified in the research notes. [Bit-cost analysis for the quadratic route](research/PFAFFIAN-SLICES.md#5-cost-and-verification)

For an arbitrary quadratic map supplied directly, the corresponding bound is $O((N+M+2)^{61})$ for $N$ input bits and $M$ output bits, with the same three outcomes. The earlier exponents 60 and 240 came from costing an earlier quadratic procedure and composing it with the signed compiler. **The project has established no polynomial upper bound for always deciding unrestricted SAT.** One guaranteed way to finish after `OUTSIDE` is to check all assignments of the $n$ active variables. That gives a complete bound of $O((L+2)^{29}) + 2^n\operatorname{poly}(L)$ bit operations. [Earlier bound derivation](research/SIGNED-BOUND-AUDIT.md#bit-cost-audit)

**Our working hypothesis** is that a deterministic transformation can preserve at least one recoverable witness whenever one exists, preserve unsatisfiability, and make enough progress to finish in polynomial total time. On our 24-variable benchmark, 25 of the 72 solutions are affinely independent, so every proper affine slice loses at least one solution. The open question is how to choose a viable branch or summarize several branches without paying for an exponential search. The exponent for a method that achieves this remains open. [Full-span theorem and witness certificate](research/FULL-SPAN-TARGET.md)

## Research results

**A weaker sufficient target for unrestricted SAT.** A deterministic polynomial-time finder for quadratic decoders could settle the general problem even if it guaranteed only a sublinear additive loss $O(L^{1-\epsilon})$ on all satisfiable inputs, for some fixed $\epsilon>0$. Apply it to polynomially many copies of a formula, evaluate at a single fixed latent input, and check the copies. The missing result is the finder's worst-case guarantee. [Copying argument and full cost](research/COMPUTATIONAL-ROUTES.md#a-sufficient-unrestricted-target-with-no-separate-coverage-promise)

**SAT can stay hard even when its solutions span the whole space.** We give a reduction to ordinary 3-CNF, and another to quadratic equations of individual polar rank at most two, where every satisfiable output has full affine span. The unresolved dense 24-variable benchmark exhibits the same obstruction: its 72 solutions include 25 affinely independent witnesses. Every proper affine slice discards at least one. [Proofs, witness certificate and verification](research/FULL-SPAN-TARGET.md)

**A hidden norm can survive even when its earlier recognition test fails.** Four-index Pfaffians recover the full three-dimensional search space of the previous 35-variable obstruction and all three genuine solutions. The recognition theorem allows arbitrarily many source couplings. A second construction encodes arbitrary SAT in systems where the Pfaffian and cubic tests both give no information. Degree four recovers every forced padding bit in that construction, even in hidden coordinates. A known positive 24-variable target still defeats the combined solver. [Theorems, costs and counterexamples](research/PFAFFIAN-SLICES.md)

**Recovering a forced slice in hidden coordinates.** A deterministic algorithm removes all variables forced by the earlier norm construction, even after the inputs, outputs and target have been translated and mixed. It decides two previously inconclusive 36-variable systems. A new witness-preserving SAT reduction keeps the high polar ranks while leaving only zero and identity as simultaneous self-adjoints. That limits how far this method alone can go. [Theorems, verification and a positive instance the solver misses](research/NORM-CONTRACTION.md)

**Arbitrary SAT can be encoded with almost full quadratic rank.** For any fixed positive exponent $\varepsilon\le 1$, a polynomial-time reduction preserves each witness exactly once and makes every nonzero combination of output equations have polar rank at least $N-N^\varepsilon$ on $N$ variables. It simultaneously guarantees rank at least $2M-M^\varepsilon$ for $M$ prescribed outputs. This identifies a limit on strategies that need a low-rank equation before they can proceed. [The reduction, its proof and verified scope](research/HIGH-RANK-PADDING.md)

Can a solver keep all feasible witnesses when incomparable forbidden regions proliferate? Exact collective redundancy is coNP-complete even for codimension-two flats. For a family requiring exponentially many flats, one affine guard and one quadratic equation describe every projection exactly. The new target-specific solver recovers the previous 24-variable miss, including a version with a second prescribed bit and hidden coordinates. A different positive input exposes the limit of low-rank search. [Proofs, bounds, and replayable cases](research/COLLECTIVE-PROJECTION.md)

A seven-variable signed CNF with 29 models made the previous solver return `OUTSIDE`. Removing contained forbidden regions recovers a checked model at the same budget. A direct bit count gave $O((L+2)^{28})$ for the signed-CNF procedure at that checkpoint, including inconclusive exits. [Counterexample, repair and bound audit](research/SIGNED-BOUND-AUDIT.md)

The [roadmap to unrestricted SAT](research/ROADMAP-TO-UNRESTRICTED-SAT.md) audits the signed-CNF reduction, explains why every compiler row fits the flat-conversion budget, and identifies the missing polynomial bound for successive eliminations.

Low-rank quadratic tests can also be compiled into forbidden affine flats while dense tests are solved on a certified affine slice. This recovers a previously missed 57-model example. A larger positive fixture records exactly how a single choice of slice can still lose the target. [Mixed witness theorem and bit bound](research/GUARDED-QUADRATICS.md)

Can one polynomial-size formula produce witnesses for exponentially many prescribed outputs? For a class of binary quadratic maps we construct and certify one such formula, even on families where serving all targets with affine pieces requires exponentially many pieces. A separate deterministic solver recognizes affine clauses admitting a nested elimination order hidden by a change of parity coordinates. The general SAT reduction is implemented; completeness for every reduced input remains open. [Quadratic witness theorems and reproducible obstruction](research/QUADRATIC-WITNESSES.md) · [Hidden affine elimination](research/AFFINE-ELIMINATION.md)

For a fixed directed matrix and an input-prescribed parity test, a deterministic solver now recovers an odd model when a supplied polynomial bound controls the distinct edge directions of one minimum-cost face. The permitted face can have exponentially many models. A strongly connected construction shows where this bound fails and why a bounded number of coordinate choices can leave an exponential obstruction. [The theorem, counterexamples and reproduction](research/FACE-PROBE.md) · [Evaluation at unbounded original deficiency](research/WEIGHTED-EVALUATION.md) · [Standing SAT objective](RESEARCH-DIRECTIVE.md)

## Small witness families for directed parity constraints

Give each vertex of a directed graph a parity label. A selected set of vertices is feasible when each selected vertex has the required number of selected successors modulo two. Can we choose a parity test and a short list of candidate sets *before seeing the labels*, so that every labeling makes at least one candidate feasible and odd on the test?

On a strongly connected graph the answer is yes exactly when some arc has no reverse arc. On any graph we characterize exactly when such a list exists and construct one in polynomial time whenever it does. With $n$ vertices, at most $n+1$ candidates suffice. Directed cycles require all $n+1$, even with the best choice of test. The classification and size bound also extend to several alternative constraints at each vertex. [Theorems and examples](research/PATH-PROBE.md) · [Lean classification](research/ChoiceRigidity.lean) · [Lean size bound](research/UniformCertificates.lean) · [Sharp cycle example](research/CycleUpper.lean)

For SAT with a **given** parity test, a second theorem constructs a basis of actual solutions on any strongly connected block whose parity conditions change between two actual downstream assignments. Fixed blocks have an exact fallback with exponential worst-case time. [SAT application and reproduction](research/DIRECTED-PROBE.md) · [Lean span theorem](research/ExceptionalDiagonal.lean) · [Solver](research/selector_probe.py)

## How much intersection data does exact counting need?

Suppose you know how many points lie in each of several events and in their labelled intersections. How many events must you intersect at a time to count the points outside their union?

There are two different answers. Suppose the union has a *pointwise inclusion–exclusion identity of degree d*. This means a single rational linear combination of intersections of at most d events takes value 1 on each covered point and 0 on each uncovered point.

| Task | Sharp worst-case intersection order |
| --- | --- |
| Compute the number of uncovered points, given the promise that a degree-d identity exists | **2d** |
| Decide whether any degree-d identity exists, and recover one on success | **2d+1** |
| Compute from only the *total* intersection size at each order, for m strictly nested events | **m**, even at degree one |

These thresholds hold for finite event systems, for every d ≥ 1, with the universe size given. Order counts the events in one intersection. The number of queries and the running time are polynomial in the number of events for **fixed** d when intersection sizes can be computed in polynomial time. A signed CNF clause is one application. Its event consists of the assignments on which that clause is false.

**See the gap with three events.** Write a point as its three membership bits. Compare the four even-parity patterns with the four odd-parity patterns. On either population, each event has size two and each pairwise intersection has size one. On the even population, half the sum of the three flags is an exact union indicator. On the odd population, the three singleton patterns force every coefficient to be one, but their sum at 111 is three. Even knowing *all* pairwise intersections cannot distinguish these cases.

The [research note](research/INTERSECTION-ORDER.md) gives the proof, sharp examples for every degree, a certified error interval when the promise fails, a parity encoding that multiplies the required intersection order, and the relationship to earlier literature. The [Lean source](research/IntersectionOrder.lean) formalizes the thresholds. The [Python implementation](research/intersection_order.py) works with an intersection-size function and includes an oracle for affine binary constraints.

## When the two models are easy and the certificate degree is hard

A connected family of three-variable scopes can encode the requirement that every variable has the same value. Its two satisfying assignments are immediate. On an even number of variables, the minimum degree of a polynomial in the original clause-falsification flags that recognizes those assignments is **exactly the minimum number of scopes covering all variables**. Deciding whether this degree meets an input threshold is NP-complete even for these width-three formulas. A polynomial-time change of variables counts the two models directly. [Mathematical note and reduction](research/CUT-DEGREE.md) · [Lean proof](research/CutDegree.lean) · [Executable counter](research/quotient_sat.py)

## SAT decision in hidden parity coordinates

The [SAT decision study](research/PARITY-DECISION.md) gives a deterministic solver for arbitrary CNF and an exact measure of one source of exponential work. Every 3-SAT instance is a restriction of a formula that splits into independent six-bit blocks after a change of parity coordinates. At each cut in the restricted construction, the solver retains exactly one state for every assignment to the original variables shared across the cut. [Lean theorems](research/ParityDecision.lean) · [Solver](research/parity_sat.py)

## Parity equations shared by admissible induced subgraphs

The [undirected graph theorem and SAT application](research/RECIPROCAL-HULL.md) describes every parity equation shared by induced subgraphs whose vertices have prescribed degree parities. There is exactly one independent equation per connected component containing a vertex labelled odd. A constructive basis gives deterministic SAT decisions for a class of cyclic affine formulas with one extra clause. The [Lean proof](research/ReciprocalHull.lean) covers the full characterization and its parity-query consequence. A [companion construction](research/ORDERED-AFFINE.md) produces reusable witnesses on ordered matched formulas and proves a worst-case lower bound on the number required.

## Reproduce the results

Use Python 3.10 or newer, Git, and [Elan](https://github.com/leanprover/elan). From the repository root run

    python verify.py --fetch-cache

The script fetches the required Mathlib modules, builds with the pinned Lean 4.36.0 toolchain, inspects the axioms of the public research theorems, and replays the Python experiment suites against their recorded outputs. On a prepared checkout, `python verify.py` skips the cache download. For the directed graph results alone, run `python -B research/check_path_probe.py`. The notes give time and space bounds for the algorithms. The exhaustive test oracles intentionally enumerate small populations.

[Local verification record](verification.json) · [Public verification runs](https://github.com/sirlordofderp/intersection-certificates/actions/workflows/verify.yml) · [Directed solver experiment output](research/component-probe-experiments.json)

## Related results in this repository

- [Hidden clause trees and exact model counting](research/TREE-RESULT.md). If some arrangement of the clauses on a tree gives only d distinct positive component counts, a solver can count models from the CNF alone. The bound of 2d on the required **certificate degree** is sharp. That degree is a different quantity from the **oracle access order** in the table above.
- [Assignment samples for patterns of falsified clauses](research/RESULT.md). The worst-case sample size for preserving all realizable false–true–false–true–false patterns across clause orders is Θ(m³ log m).

## Status and provenance

This is an AI-assisted research note, open for mathematical review. Lean checked the listed theorem statements. The Python algorithms were differentially tested against exhaustive calculations. Independent peer review and historical priority remain open. The original motivation was the equality-side search for constructive SAT algorithms. The results give conditional algorithms and sharp information bounds, and general P versus NP remains open. [Attribution and licensing](PROVENANCE.md)

## License

The original research notes, Lean proofs, and Python code are licensed under the [Apache License, Version 2.0](LICENSE).
