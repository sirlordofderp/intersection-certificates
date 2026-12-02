# A research plan for the prescribed parity test

The baseline is public commit [1030ef1](https://github.com/sirlordofderp/intersection-certificates/commit/1030ef1e7abdfbcd6716a72f044a5b9bb252c4ee). Its verification run passed 167 Lean theorem audits and 12 experiment suites. The next target is a deterministic polynomial-time witness-or-invariance algorithm on one fixed asymmetric block with a *supplied* probe. For binary matrix $N$ and vector $a$, return $x$ with $x_i(Nx)_i=0$ for every $i$ and $a^\top x=1$, or correctly decide that all models have even probe. A solution transfers to arbitrary explicit option lists by the polynomial selector projection. The shortfall-one promise still limits the resulting SAT algorithm. [Baseline verification](https://github.com/sirlordofderp/intersection-certificates/actions/runs/46874657053) · [Directed reduction](DIRECTED-PROBE.md) · [Selector projection](SelectorLift.lean)

## First experiment and proof target

Write $D(N,a)$ for the odd-model decision problem. Choose a probed coordinate $i$. If its diagonal is zero, its unit vector is already a witness. Otherwise put this coordinate first and write

$$N=\begin{pmatrix}1&u^\top\\v&M\end{pmatrix},\qquad a=\binom{1}{b}.$$

There is an exact elimination rule

$$D(N,a)=D(M,b)\ \lor\ D(M+vu^\top,b+u).$$

The first branch sets $x_i=0$. The second sets $(Nx)_i=0$, hence $x_i=u^\top z$ for the remaining variables $z$. Substitution gives the displayed matrix and the transformed probe. Every solution is in at least one branch, and every reduced witness lifts to an original witness. The two branches overlap when $u^\top z=0$. This is the binary complementary-variable version of a principal pivot followed by restriction. [Classical principal pivot transform](https://arxiv.org/abs/math/9807132)

**Why this is the first target.** On the slice $u^\top z=1$, the rank-one matrix update simply adds the fixed vector $v$ to $Mz$. At active coordinates that is a change of diagonal labels, precisely the operation controlled by the existing two-context theorem. The slice also flips the required value of $b^\top z$ between the branches. An unconditioned joint span can forget which context supplied a point and whether it obeyed the slice. The first substantive proof target is a way to preserve that information through repeated eliminations with polynomially bounded work. The single-step identity has a written derivation. Polynomial closure under repetition is a research question. [Two-context span](ExceptionalDiagonal.lean)

**Pilot.** The replay begins with every order-four binary matrix and every nonzero probe. It takes systems with one strongly connected block after simplification, no recognized fixed-block solver, and no shortest-path witness. On each surviving pair it eliminates the least-indexed probed coordinate, enumerates the two three-variable witness sets, lifts them, and compares their union with the complete four-variable truth table.

| Branches containing an odd model | Pairs |
| --- | ---: |
| Only $x_i=0$ | 368 |
| Only $(Nx)_i=0$ | 2,302 |
| Both | 690 |
| Neither | 13,398 |

This pilot covers 16,758 residual pairs. It rules out always taking the same branch for that pivot convention. It establishes no lower bound on an adaptive pivot rule. The committed count of 6,344 satisfiable shortest-path misses through order four includes systems solved by later methods. It measures a different population. Replay with **python -B research/check_fixed_probe_split.py**. [Pilot code](check_fixed_probe_split.py) · [Shortest-path baseline](GEODESIC-PROBE.md)

## Research sequence

1. **Identify what a safe branch merge must remember.** Start from the span of the augmented vectors $(1,z)$ separately on each parity slice and in each context. Test whether two subproblems with the same candidate summary can be distinguished by a later prescribed probe or elimination. Minimize counterexamples, then construct growing examples to test whether the observed loss is unbounded. As an exact comparison, multiplying $(1,z)$ by a slice indicator uses degree at most two. Track whether repeated restrictions force rising degree. The cost ledger includes generating the features, merging states, and recovering an actual input witness.
2. **Try to avoid or control branching.** Search for a choice of pivot, separator, or canonical equivalent system with a provable polynomial bound on the total states visited. Use restricted input families to isolate why a rule works. Include genuine negative cases, rows with long parity masks, ties between pivot choices, and connected families that escape both Horn and reciprocal solvers. A useful intermediate result is an exact algorithm polynomial on an unbounded family of previously enumerated blocks, together with a recognizable structural hypothesis. If a restricted technique fails, seek a family proving a lower bound for that particular technique.
3. **Use the algebraic formulations as independent routes.** Compare the signed branch update with gained principal minors and circuits containing the distinguished column. A reduction to determinant equality must preserve the direction of containment and the same option choices on both sides. A circuit search must preserve the terminal and at most one column per pair. Also test deterministic substitutions for the existing randomized affine-clause polynomial, with explicit bounds on field size, bit length, number of evaluations, and construction time. Fixed deficiency already has a one-sided randomized polynomial-time algorithm. An NP-hardness claim for that promise under deterministic many-one reductions would imply $\mathrm{NP}=\mathrm{RP}$. [Determinant equality](https://arxiv.org/abs/2410.01961) · [Terminal circuit](TerminalCircuit.lean) · [Randomized deficiency algorithm](https://airaxiv.com/papers/pdf/2611.0031/?v=1)
4. **Recover reusable witnesses and address simultaneous constraints.** A general exact one-probe oracle gives an actual affine basis using $O(r^2)$ calls. Use the existing self-reduction when reporting a basis. For two simultaneous prescribed tests, use the fact that families with the same span can differ on their intersection with two hyperplanes. Test whether the conditioned summaries developed in step 1 suffice. Track polynomial time for fixed test count separately from dependence on a growing count. On previously constructed ordered systems, serving every possible $k$-test query with one universal list already costs $\Omega_k(r^k)$ points in the worst case. Progress toward arbitrary SAT requires parameter control or a query-specific algorithm that avoids this output-size cost. [Prior bounds and examples](ORDERED-AFFINE.md)

## Checks and stopping conditions

Before claiming a general algorithm, prove soundness, completeness, witness recovery and a worst-case bit-complexity bound in the explicit input length. Exercise both the normalized model and the original signed input entry point. Use the pinned Lean environment for the central theorem, all order-four matrices as an exhaustive oracle, then selected larger adversarial families against direct enumeration where feasible. Larger timings describe behavior only.

Keep independently replayable checkpoints on a topic branch. The next checkpoint should contain either a proved compression rule with its complexity bound or a minimal counterexample to the proposed summary and a precise surviving conjecture. Record exactly which claim Lean verified. Keep published results distinguishable from conjectures. Use High or Very High throughout. An Ultra request needs a specific surviving conjecture, substantial evidence, and a named unresolved mathematical step.
