# A research plan for the prescribed parity test

Subsequent work verifies the normalized expansion, derives a residual bound that survives recovery, and identifies separate barriers to arbitrary evaluation and sparse substitutions. [Weighted evaluations](WEIGHTED-EVALUATION.md) · [Standing SAT objective](../RESEARCH-DIRECTIVE.md)

The deterministic weight step now succeeds under an explicit bound on edge directions of an optimal face of the odd models. Strongly connected examples give both an exponential solution family within the guarantee and an exponential direction obstruction to bounded coordinate refinement. [Constructive result and revised next question](FACE-PROBE.md)

The baseline is public commit [1030ef1](https://github.com/sirlordofderp/intersection-certificates/commit/1030ef1e7abdfbcd6716a72f044a5b9bb252c4ee). Its verification run passed 167 Lean theorem audits and 12 experiment suites. The next target is a deterministic polynomial-time witness-or-invariance algorithm on one fixed asymmetric block with a *supplied* probe. For binary matrix $N$ and vector $a$, return $x$ with $x_i(Nx)_i=0$ for every $i$ and $a^\top x=1$, or correctly decide that all models have even probe. A solution transfers to arbitrary explicit option lists by the polynomial selector projection. The shortfall-one promise still limits the resulting SAT algorithm. [Baseline verification](https://github.com/sirlordofderp/intersection-certificates/actions/runs/46874657053) · [Directed reduction](DIRECTED-PROBE.md) · [Selector projection](SelectorLift.lean)

## What the attached paper changes

The earlier plan already cited OpenAI Codex and Yichuan Wang's *Solving affine-clause satisfiability by maximum rank deficiency* (v1, November 23, 2026). Reading its four-page proof changes the order of attack. The first target is now an explicit deterministic test for the paper's weighted polynomial on our fixed-block inputs. Branch elimination becomes a way to design and falsify such tests. [Paper, Theorem 1 and Sections II–IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1)

* **Parameter and guarantee.** The parameter $k$ is the maximum, over clause subfamilies, of the number of clauses minus the rank of their normals. Lemma 2 extracts an $r+k$-clause core of rank $r$ and gives a polynomial-time witness lift. Theorem 1 finds a correct assignment on a satisfiable input with probability at least $1-\epsilon$, in $2^k\operatorname{poly}(L)\log(1/\epsilon)$ bit operations and polynomial space. Failure on a trial leaves satisfiability unresolved. This covers arbitrary clause width and, at constant error, even $k=O(\log L)$ in randomized polynomial time.
* **Location of the randomness.** Equation (2) gives every literal occurrence an independent weight and sums the product of weighted clause truth forms over Boolean assignments. Lemma 3 says this formal polynomial is nonzero exactly on satisfiable cores. Randomness chooses a field evaluation that detects nonzeroness. After a nonzero evaluation, linearity lets the algorithm fix an original literal in each clause while preserving nonzeroness. The remaining linear equations have a unique Boolean solution, which lifts and can be checked against the input.
* **Why one evaluation is cheap.** Equations (3)–(5) encode row allocations with square-zero variables. Translation eliminates $r$ pivot variables. Equation (6) computes the remaining top coefficient from $2^k$ subset specializations, processed one at a time in truncated univariate series. Section IV.C handles singular slope matrices by perturbing the pivot diagonal and interpolating the numerical sum back at zero. That interpolation removes the singularity of an evaluation. Choosing occurrence weights that detect a nonzero formal polynomial is the remaining derandomization step.
* **Verification boundary.** Page 4 reports Lean formalizations of the matched-core criterion, the regular-pivot identity, and the squarefree coefficient identity. The bit-complexity analysis is in the paper. Our baseline already has a matched-core Lean criterion and an independent cofactor evaluator for $k=1$. Its general surplus evaluator has rank-dependent enumeration and does not implement the paper's full $2^k$ bound. We will reuse the existing evaluator at $k=1$ and reproduce the paper's evaluator when extending to growing $k$. [Repository comparison](ORDERED-AFFINE.md) · [Local evaluator](affine_shortfall.py)

## First proof target after reading the paper

For a fixed binary matrix $N$ and the supplied probe $a$, express row $i$ as $(x_i=0)\lor((Nx)_i=0)$ and attach the single test $a^\top x=1$. The two row weights in Equation (2) can be specialized to $1+t_i$ and $t_i$ in characteristic two. Give the probe weight one. Writing $y=Nx$, the resulting polynomial has the exact expansion

$$
Z_a(t)=\sum_{\substack{x\in\mathbb F_2^r,\ x_i y_i=0\ \forall i\\a^\top x=1}}
       \ \prod_{i:x_i=1}t_i\,
       \prod_{j:y_j=1}(1+t_j).
$$

This specialization follows by evaluating the row's two truth indicators. When $(x_i,y_i)$ is $(0,0),(1,0),(0,1),(1,1)$, its factor is respectively $1,t_i,1+t_i,0$. An inclusion-minimal odd model contributes its support monomial with coefficient one because a different contributor to that monomial would be a proper submodel with odd probe. The specialization therefore preserves nonzeroness for the *original* probe. This is a written deduction from Equation (2), pending a local Lean proof and a historical novelty review.

**Find an explicit family of polynomially bounded weights.** Substitute $t_i=T^{w_i}$ with positive integer weights. If exactly one actual odd model has minimum weight, its leading term survives. The univariate degree is at most $W=\sum_i w_i$ because $x$ and $Nx$ have disjoint supports on every model. For $W$ polynomial in the input length, evaluation at $W+1$ distinct extension-field elements decides whether that substitution is identically zero. The paper's recovery procedure applies at any nonzero evaluation. A polynomial-time construction of polynomially many such substitutions, guaranteed to detect every positive input, would decide the fixed prescribed-probe case deterministically. Isolation is a sufficient condition. Higher coefficients may survive a tie.

There is a useful existence bound to avoid mistaking existence for construction. The classical isolation lemma gives each nonempty family probability at least $1/2$ of a unique minimum with independent weights from $1$ to $2r$. There are at most $2^{r^2+r}$ pairs $(N,a)$ at order $r$. A union bound gives a single list of $r^2+r+1$ weight vectors that works for every pair at that order, for $r\ge1$. This provides nonuniform existence. The research target is an explicit, efficiently constructible list or an input-specific deterministic method with the same guarantee. Enumerating all permutations or using superincreasing weights with exponential evaluation degree would miss the complexity target. [Mulmuley, Vazirani and Vazirani](https://doi.org/10.1145/28395.383347)

**Pilot and cancellation fixture.** On the earlier 16,758 four-variable residual pairs, equal weights detect 3,192 of 3,360 positive cases. Increasing weights $(1,2,3,4)$ detect all 3,360. Every negative has zero polynomial. At order five, rows $(5,26,27,22,15)$ and probe mask $3$ escape the same baseline methods. Their only odd models are masks $14,21,22$, with least significant bit denoting coordinate one. With weights $(1,2,3,4,5)$ their three contributions are

$$
T^9(1+T)(1+T^5),\qquad T^9(1+T^2),\qquad T^{10}(1+T)(1+T^4).
$$

They sum to zero identically. Swapping the first two weights gives mask 14 a unique minimum of eight and recovers a nonzero polynomial. The checker uses exact binary polynomial coefficients, then verifies both specializations on all 32 elements of a field against the separate cofactor evaluator applied to the original weighted clauses. Degree is at most 15 in each case. Replay with **python -B research/check_prescribed_weights.py**. The pilot's truth-table enumeration is an experimental oracle. [Replay code](check_prescribed_weights.py)

## Using the previous branch experiment

Write $D(N,a)$ for the odd-model decision problem. Choose a probed coordinate $i$. If its diagonal is zero, its unit vector is already a witness. Otherwise put this coordinate first and write

$$N=\begin{pmatrix}1&u^\top\\v&M\end{pmatrix},\qquad a=\binom{1}{b}.$$

There is an exact elimination rule

$$D(N,a)=D(M,b)\ \lor\ D(M+vu^\top,b+u).$$

The first branch sets $x_i=0$. The second sets $(Nx)_i=0$, hence $x_i=u^\top z$ for the remaining variables $z$. Substitution gives the displayed matrix and the transformed probe. Every solution is in at least one branch, and every reduced witness lifts to an original witness. The two branches overlap when $u^\top z=0$. This is the binary complementary-variable version of a principal pivot followed by restriction. [Classical principal pivot transform](https://arxiv.org/abs/math/9807132)

**How the split informs weight selection.** On the slice $u^\top z=1$, the rank-one matrix update simply adds $v$ to $Mz$, a change of diagonal labels at active coordinates. The slice also flips the required value of $b^\top z$ between the branches. Try to use the pivot or slice to give colliding witness supports different weights. To compose weighted sums from child problems, account for the overlap where $u^\top z=0$. The displayed decision rule is an OR, and adding the two polynomials in characteristic two can cancel shared witnesses. Any recursive scheme needs a proof of the number of distinct states and of the largest resulting degree. [Two-context span](ExceptionalDiagonal.lean)

**Pilot.** The replay begins with every order-four binary matrix and every nonzero probe. It takes systems with one strongly connected block after simplification, no recognized fixed-block solver, and no shortest-path witness. On each surviving pair it eliminates the least-indexed probed coordinate, enumerates the two three-variable witness sets, lifts them, and compares their union with the complete four-variable truth table.

| Branches containing an odd model | Pairs |
| --- | ---: |
| Only $x_i=0$ | 368 |
| Only $(Nx)_i=0$ | 2,302 |
| Both | 690 |
| Neither | 13,398 |

This pilot covers 16,758 residual pairs. It rules out always taking the same branch for that pivot convention. It establishes no lower bound on an adaptive pivot rule. The committed count of 6,344 satisfiable shortest-path misses through order four includes systems solved by later methods. It measures a different population. Replay with **python -B research/check_fixed_probe_split.py**. [Pilot code](check_fixed_probe_split.py) · [Shortest-path baseline](GEODESIC-PROBE.md)

## Research sequence

1. **Certify the specialization.** Formalize the support expansion, its nonzero criterion and the unique-minimum implication. Exercise singular numerical choices, forced coordinates, zero probes and selector-projected option lists. Compare the cube sum, the existing cofactor evaluator and recovered original assignments.
2. **Attack the collision in a way that scales.** Derive weight choices from the input's rank-one splits or the paired-column circuit representation. Check the five-variable fixture, its coordinate permutations, and growing connected examples. Charge for every tie-breaking weight, call and bit of field arithmetic. Seek an explicit hit theorem on an unbounded recognizable family escaping today's special cases, or a parametric family defeating a precisely defined substitution scheme. Enumerating the unknown odd models to choose weights is circular.
3. **Keep an independent exit if weights keep cancelling.** Seek a direct symbolic identity test for this particular weighted polynomial, or exact conditional summaries for repeated rank-one splits. For determinant or circuit reductions preserve the direction of support containment, the distinguished terminal, and the paired choices. The older single-step recurrence and its negative cases remain regression tests. [Determinant equality](https://arxiv.org/abs/2410.01961) · [Terminal circuit](TerminalCircuit.lean)
4. **Expand the scope against the right benchmark.** A general exact one-probe oracle gives a basis of actual assignments using $O(r^2)$ calls. For multiple simultaneous constraints use the paper's $2^k$ randomized evaluator as the comparison. Cross-check Equations (5)–(6) against exhaustive values and the older rank-dependent evaluator before relying on a port. Track the hitting-family size and degree as $k$ grows. A deterministic shortfall-one algorithm would settle that promise. Arbitrary SAT still requires handling unbounded deficiency or a proved polynomial-size reduction controlling it. [Prior list-size lower bounds](ORDERED-AFFINE.md)

## Checks and stopping conditions

Before claiming a general algorithm, prove soundness, completeness, witness recovery and a worst-case bit-complexity bound in the explicit input length. Exercise both the normalized model and the original signed input entry point. Use the pinned Lean environment for the central theorem, all order-four matrices as an exhaustive oracle, then selected larger adversarial families against direct enumeration where feasible. Larger timings describe behavior only.

Keep independently replayable checkpoints on a topic branch. The next mathematical checkpoint is a Lean-checked specialization and a proof or counterexample for a structure-derived family of weights on growing blocks. The original paper supplies the randomized baseline. This revision supplies a written specialization, two pilots and a cancellation fixture. No new Lean theorem or deterministic worst-case time bound is claimed at this checkpoint. Use High or Very High throughout. An Ultra request needs a specific surviving conjecture, substantial evidence, and a named unresolved mathematical step.
