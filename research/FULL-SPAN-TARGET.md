# SAT remains hard when its witnesses span the entire space

**Theorem.** There are deterministic polynomial-time reductions from unrestricted SAT to each of the following two problems with a promise. A NO instance has no solutions. On every YES instance, the affine hull of the solutions over $\mathbb F_2$ is the entire ambient space, including every new coordinate introduced by the reduction.

1. Ordinary signed CNF of width at most three.
2. A prescribed binary quadratic target in which each displayed scalar equation has polar rank at most two.

The reductions recover an original witness from every output witness. For both representations, deciding whether the solution set contains a full affine basis is NP-complete. A certificate consists of $N+1$ satisfying assignments whose differences from the first have rank $N$. The reductions establish hardness even with the empty-or-full-span promise.

This answers a specific question about our solver. A procedure could be perfect at finding every affine equation shared by all models and still have no equation with which to start on an NP-hard family. A procedure that preserves **at least one** witness, or that uses a nonlinear description of the whole fiber, remains possible.

## The dense 24-variable target

The previous positive target 211615 has **72 solutions and affine dimension 24**. The count comes from an exhaustive pass over all 16,777,216 inputs. A short independently checkable certificate proves the dimension alone. Take the 25 assignments in the recorded results, evaluate the original 18 equations at each, subtract the first from the other 24 by bitwise XOR, and row-reduce the differences. There are 24 pivots. Lean checks both the evaluations and that pivot count by kernel reduction. The count of 72 is an exhaustive computational result. [25 witnesses](full-span-experiments.json) · [Lean checks](FullSpanTarget.lean)

Thus, on this actual benchmark, **every proper affine slice discards a genuine solution**. Some slices retain other solutions. The degree-four solver still returns an inconclusive answer; the exhaustive oracle used to characterize the benchmark is separate. [Solver result](pfaffian-slice-experiments.json)

## A width-three construction with full span

Start with any ordinary 3-CNF $F$ on $n$ variables. Introduce copies $x,y$ and a selector $t$. Require $F(x)$ when $t=1$ and $F(y)$ when $t=0$. For each source clause append the literal disabling it on the inactive sheet. This intermediate formula has width at most four. If $s$ is any source witness, the slice $t=1,x=s$ allows all $y$, and $t=0,y=s$ allows all $x$. Taking $x=y=s$ allows both values of $t$. Differences of models therefore span every base-coordinate direction.

For each width-four clause $g\lor a\lor b\lor c$, with $g$ the disabling literal, introduce a fresh $z$ and use

$$ (g\lor a\lor z)\quad\land\quad(\neg z\lor b\lor c). $$

The projection onto the old coordinates is exact. To see that the auxiliary bits preserve full span, focus on one split clause. Set its copy inactive and put $s$ in the other copy. In the inactive copy, choose an input satisfying literal $b$. The first clause holds by $g$, the second by $b$, so this $z$ is free. All other split bits can be chosen independently to satisfy their own two clauses. Two models differing only in this specific $z$ give its unit direction. This works for every split bit, possibly at different base assignments. The span of model differences contains the entire projection kernel and projects onto the entire base space. It is therefore the whole enlarged space.

The active copy immediately yields a source witness. With $m$ source clauses the construction uses at most $2n+1+2m$ variables and $4m$ clauses. Ordinary SAT first reduces to 3-SAT using the standard polynomial transformation. The construction works as written with repeated literals, unit clauses, empty clauses and empty conjunctions. [Implementation](full_span_target.py)

## A quadratic construction with low-rank equations

For an arbitrary explicit $F:\mathbb F_2^n\to\mathbb F_2^m$ and target $y$, put $r=\binom n2$. Use the graph

$$G(x)=(x,(x_ix_j)_{i<j})\in\mathbb F_2^{n+r}.$$

This graph spans its entire ambient space affinely. An affine form evaluated on the graph is a squarefree polynomial of degree at most two. Evaluation at zero determines its constant, evaluation at unit vectors determines its linear coefficients, and evaluation at pairs determines each remaining coefficient. Consequently the zero form is the only affine form vanishing on the whole graph. Every residual $F_j(x)+y_j$ is an affine form $E_j$ on the graph coordinates.

Use two copies $X,Y$ of the graph, enforced by the quadratic equations $w_{ij}+x_ix_j=0$ in each copy. Impose $t E_j(X)=0$ and $(1+t)E_j(Y)=0$ for every output. The selector determines which input to recover. The graph equations have polar rank two, and a product of two affine forms has polar rank at most two. For each source witness there are exactly $2^{n+1}$ extensions mapping back to it, counting the selector and the freely chosen original input in the inactive copy. An unsatisfiable source has none.

On a satisfiable source, fix a witness $s$. The equations admit $(G(s),G(u),1)$ and $(G(u),G(s),0)$ for every $u$. Differences within each sheet span its inactive graph coordinates. At $u=s$, flipping the selector gives its unit difference. This proves the full-span promise. Invertible affine changes preserve the span conclusion. Under an input change each displayed row also keeps its polar rank. The previous signed-SAT compiler supplies the unrestricted reduction into the quadratic source class.

The constructed map has $2(n+r)+1$ inputs and $2r+2m$ outputs. All quadratic coefficients are explicit. With $U=n+m+2$, even expanding a dense binary coefficient array uses $O(U^6)$ bits. Computing the coefficients by direct bit packing, verifying and recovering a witness, and populating that array fit the loose bound $O(U^{10})$ bit operations with polynomial space. For the signed 3-CNF construction a sparse literal-list implementation has linear literal count and $O((L+2)^2)$ bit cost with binary indices for explicit input length $L$. The supplied Python implementation stores literal indices as one-hot integers. Allowing for their full bit lengths and input validation, $O((L+2)^3)$ bit operations suffice with the project's explicit variable convention. These are bounds for the **reductions**. The promise still contains the full difficulty of SAT decision.

## Verification, attribution and consequences

Lean proves uniqueness of squarefree coefficients, the spanning argument for the selected monomial graphs and the general auxiliary-coordinate toggle lemma. The implementation was checked exhaustively on 60 small quadratic targets and 28 signed formulas, with the projections, recovered witnesses and affine dimensions compared against the original formulas. The truth-table oracle splits off low bits for bit-parallel evaluation and visits the remaining bits in Gray order. Each of the 72 models in the dense case was also checked against the ordinary coefficient evaluator. [Lean](FullSpanTarget.lean) · [Replay](check_full_span_target.py) · [Machine audit](../verification.json)

Affine envelopes and their computation from other input representations are established topics. The arguments here specialize familiar selector, clause-splitting and monomial-graph constructions to the explicit full-span promise and its consequences for the project's solver. Priority for this precise promise is open. [Zanuttini on affine approximation](https://frontiersinai.com/ecai/ecai2002/pdf/p0287.pdf) · [Henshall et al. on the affine envelope for decision diagrams](https://doi.org/10.4086/cjtcs.2010.011)

**Next mathematical question.** Seek a polynomial-cost reduction that can choose among alternative continuations while guaranteeing survival of at least one source witness. The constructions above give a controlled test: on their YES outputs unconditional affine equalities convey no information at all, yet either selector choice preserves satisfiability. On a general instance the two choices can have different feasibility. The missing theorem is how to identify a viable choice, or summarize both, without recursively paying for both branches. The dense benchmark provides a second test without a supplied selector. Exhausting successively larger sets of affine consequences cannot settle this question.
