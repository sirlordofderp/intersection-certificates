# One affine step, two steps encoding SAT

[Construction](winding.py) · [Lean lemmas](WindingLift.lean) · [Checks](check_winding.py) · [Replay](winding-experiments.json) · [Audit](../verification.json)

**Results for independent review.** For graph 3-coloring, all immediate admissible winding extensions of a specified parent can be constructed as one binary affine space in deterministic polynomial time. Asking whether a specified admissible parent has a grandchild is NP-complete. This holds even on bipartite graphs supplied with a coloring, with *every* first extension admissible. On the hard instances a grandchild already guarantees an actual coloring in the prescribed class. The proofs below are written mathematics with selected Lean steps. No unrestricted polynomial SAT algorithm or priority claim follows.

Two companion results describe the Boolean function of the parent. [Connectivity](WINDING-NETWORK.md) shows exponential costs for listing **either** side by affine spaces, even with an easy alternative computation. [Span programs](WINDING-PROGRAM.md) characterize the whole mod-four to mod-eight rejection test up to polynomial size and input substitution.

## 1. Coordinates and the integer problem

Use explicitly listed finite undirected simple graphs with $n$ vertices and $m$ edges. Fix an orientation and a spanning forest. Number the $r=m-n+c$ nonforest edges (chords), where $c$ counts components. Write $a_W$ for the signed chord multiplicities in a walk $W$. An edge labeling assigning opposite values to the two directions can be put in forest coordinates by subtracting the differences of its root-to-vertex forest path sums. The forest becomes zero, and every closed-walk sum is unchanged. In particular the fundamental cycle of chord $j$, traversing that chord positively, reads its coordinate. These identities also show that changing forests gives an invertible integral coordinate change.

In a proper coloring by residues modulo three the color difference on each edge has a unique representative $y_e\in\{-1,1\}$. Its sum around any closed walk is divisible by three. Write $w_j$ for the fundamental sum divided by three. The sum on $W$ is $3a_Ww$, by the forest normalization. Thus for length $\ell$ the winding lies in
$$
A_\ell=\{s\in\mathbb Z:3|s|\le\ell,\quad s\equiv\ell\pmod 2\}.
$$
Call $u$ **admissible modulo even $M$** if every simple cycle evaluates into $A_\ell\bmod M$. These conditions extend to all closed walks since a reversal contributes zero at length two and $A_i+A_j\subseteq A_{i+j}$. Split repeatedly at repeated vertices. Modulo two the only possible vector is the fundamental length parity vector $b$, and it works by applying forest normalization to label one on every edge over the binary field.

For an integer vector, membership in every $A_\ell$ is also sufficient. Give a forward chord offset $d_e=3w_e$, a reverse chord the opposite offset, and forest edges zero. Use directed lengths $1-d_e$ in both directions. Their sums are nonnegative on cycles and reversals. Shortest distances $p$ from one fixed root per component therefore exist and need at most $n-1$ edges. Every directed length modulo two equals the difference of forest-depth parities by the fundamental parity condition. Consequently $d_e+p_v-p_u$ is odd on each edge $u\to v$. Both distance inequalities bound it between $-1$ and $1$. The colors $p\bmod3$ realize exactly $w$ by telescoping. The implementation `Graph.realize` also checks the winding. An extra relaxation round detects negative cycles.

If $M>2(n+1)^2$, the centered representatives of an admissible vector are already feasible integers. Their magnitudes are at most $n/3$ by the fundamental checks. On a simple cycle the integer sum has magnitude at most $n^2/3$, so no distinct member of $A_\ell$ can agree with it modulo $M$. This suffices even if a large modulus is supplied in binary.

## 2. All children without listing cycles

Take a canonical admissible $u$ modulo $M$. A child is $u+Mz$ modulo $2M$ with $z\in\mathbb F_2^r$. Each walk sees just two possible child values. At least one is allowed by admissibility of the parent. A walk with exactly one choice fixes one affine parity of $z$, even if some chords repeat.

To separate a candidate, start a breadth-first search at each vertex, storing endpoint, residue modulo $2M$ and path-length parity, initially the start with two zeros. Traversing a chord adds its signed candidate coordinate. Record one predecessor per state and search through length $n$. A return to the start with forbidden residue gives a violated walk. A shorter return with the same state would also violate, because the allowed sets grow under length increments of two. The test on an even modulus $Q$ uses the centered representative of minimum absolute value, testing parity and magnitude. Every simple cycle is included, and the closed-walk argument proves soundness. These searches work even on disconnected graphs and empty forests.

Maintain the affine solutions of rows already collected. Test an affine origin and that origin plus each individual basis vector. If all pass, each implicit affine equation holds throughout their affine hull. Otherwise a failed walk yields a row requiring the opposite parity. Its addition strictly drops dimension or makes the system inconsistent. There are at most $(r+1)^2$ oracle calls, allowing the final test. This is implemented by `extensions`. Beyond the large-modulus threshold in Section 1 each admissible parent has just its integer lift, so one can switch to the direct test there.

**Reuse of a contradiction.** In the inconsistent case take a binary dependent subsystem with conflicting right sides, obtained by keeping the row combinations under elimination. At most $r+1$ walks suffice. If $s_i$ are their uniquely allowed residues at the child level, $2d=\sum_i a_i$ is even coordinatewise. Any other parent $u'$ with the same individual walk residues modulo $M$ must satisfy
$$
2d\,u'\equiv\sum_i s_i\pmod{2M}
$$
to have a child. The increment of $2d$ applied to $Mz$ vanishes. At $u$ the discrepancy is $M$ modulo $2M$ by conflicting parity. Among siblings of the form $u'=u+(M/2)h\bmod M$, retain $\bar a_i h=0$ and $\bar d h=0$ over the binary field to preserve the obstruction. Here $M$ is divisible by four and bars mean reduction modulo two. This proves the entire reported failure flat is sound. `check_failure` recomputes the rows, residues and conflict. Negating all windings preserves failure too.

The four parallel paths of lengths $3,4,3,4$ exhibit the gap. Normalize the first path label to zero. All eight parity choices pass modulo four. With labels $(0,1,2,3)$ the successive differences, including wraparound, must each lift to $+1$ at length seven. Their sum four contradicts telescoping modulo eight. Reversal gives the second dead parent. The graph is colorable by giving each length-three path sum three and each length-four path sum zero in signed steps.

## 3. Seven edges suffice with a pinned inner layer

Suppose a hub has neighbors $A$, all remaining vertices $D$ have an $A$-neighbor, and every $A$-vertex has an $A$-neighbor. Use as forest the hub spokes and one attachment per outer vertex. We call this a pinned graph at this hub.

**Theorem.** For a parity-compatible mod-four choice, a mod-eight child exists iff there is an actual coloring with that mod-four winding. Testing just the closed walks through length seven on the candidate child suffices, and the child is unique when it exists.

First each cross edge has residue zero, since returning via the hub gives length four. Each same-layer edge has winding $+1$ or $-1$ in its root walk of length three or five. These residues are forced by the mod-four choice. Orient same-layer edges along $+1$. A directed two-step inner path is forbidden by its length-four closure of sum two. The inner vertices are therefore pure sources or sinks. Assign them heights $+1$ and $-1$ respectively, with the hub at zero.

For outer vertices, mark $P(p)$ if a positive inner neighbor exists. Call $p$ high if it has a directed outer edge to a vertex with $P$ or to one with an outgoing outer edge. Give it height $2$ if high, $0$ otherwise if it has $P$ or an outgoing outer edge, and $-2$ otherwise.

To verify the rule, each of the following directed patterns has three positive edges and closes via the hub in seven steps, which would give the forbidden sum three.

* Three consecutive outer arcs.
* An inner arc ending at an attachment of the start of two outer arcs.
* Two outer arcs followed via an attachment by an inner arc.
* A single outer arc with an incoming inner arc at an attachment of its start and an outgoing inner arc at an attachment of its end.

Cross edges and root paths contribute zero. The second and fourth patterns prevent a high vertex from having a negative inner neighbor. A positive neighbor rules out height $-2$ by definition. Hence cross edges differ by one. On any outer arc $p\to q$, the first and third patterns prevent $q$ from being high. If $q$ has height zero, $p$ is high. If $q$ has height $-2$, then $p$ has height zero or two. Every directed same-layer edge descends by two or four. The heights modulo three give a coloring. Along each such edge the unique signed step $y$ satisfies $h_p+y-h_q=3$, and on cross and hub edges that sum is zero. This proves the specified winding. Necessity follows by summing the coloring steps.

`forbidden` emits the same five types of obstructions, including the inner pair. A pattern and its reverse are jointly excluded by one signed not-all-equal (NAE) constraint on the traversal signs. The two- or three-sign failure is an affine flat of codimension at most two. Thus a polynomial list of small failure flats is available **even on the SAT encoding below**. Testing outside their union is still a global problem.

## 4. Unrestricted signed SAT, with recovery

The implemented compiler `compile_cnf` densifies occurring names, removes repeated literals and tautologies, and splits long clauses by the usual fresh-variable chain. In detail replace $a\lor b\lor R$ by $(a\lor b\lor x)\land(\neg x\lor R)$ and iterate on the suffix. Existential elimination of $x$ reverses the step. Pad a clause of length $j<3$ by $3-j$ fresh variables and take all $2^{3-j}$ sign patterns. A false original clause makes one padded clause false under any extension. This covers the empty clause too.

Introduce a shared reference $F$ interpreted as false, and for each exact triple use a private $s$ with
$$
\operatorname{NAE}(a,b,s)\land\operatorname{NAE}(\neg s,c,F).
$$
Existentially this is $a\lor b\lor c$. Every triple has distinct underlying variables. For each variable including $F$ place two adjacent opposite literal vertices in $A$. Each NAE triple gives a disjoint outer triangle with its three vertices attached respectively to the indicated literals. Color the hub zero. Each literal pair takes the two other colors. A triangle can be completed precisely when its three neighbors do not all have one color. In the mixed case use zero and the opposite color at the two equal positions, and the remaining color at the third. Interpret a literal as true when its color differs from the reference. This handles global reversal. `recover` verifies every original clause with the original variable names.

The graph has no four-cycle. Through the hub it would need a second common neighbor of two inner vertices. Outside the hub the inner graph is a matching, the outer graph is disjoint triangles, a port has only one inner neighbor, and no two ports of a triangle use the same or complementary variable. These facts exclude respectively cycles in a layer and all mixed cases. Hence **every parity-compatible mod-four vector passes**. Odd lengths at least three allow both odd residues, even lengths at least six allow both even ones. All coordinates are odd in the indicated forest.

It follows that from the canonical mod-two parent it is NP-complete to decide existence of a grandchild. One can guess its vector and check admissibility in polynomial time. The reduction above proves hardness, and every accepting vector recovers a genuine signed model. This also proves hardness of choosing a surviving mod-four parent despite the complete list of local failure flats. The individual parent check remains polynomial.

## 5. Moving the same test inside bipartite graphs

Subdivide every edge into a path of $t$ edges for a power of two $t\ge2$. Retain the corresponding forest, taking all segments except one on each former chord. The simple cycles correspond by contraction, with lengths multiplied by $t$. Prescribe parent $tb$ modulo $2t$. All choices at the next two levels are multiples of $t$. Dividing by $t$ identifies them exactly with the original choices modulo four and eight. Indeed
$$
3|tx+tMj|\le t\ell\quad\Longleftrightarrow\quad 3|x+Mj|\le\ell .
$$
Original parity is already fixed by the prescribed parent. Omitting that condition would invalidate the argument for even $t$. Thus every immediate child is admissible and grandchild existence is NP-complete, already for $t=2$. Each original signed step can be repeated $t$ times to realize the corresponding scaled winding. All original vertices can instead be given the same bipartition color, yielding an easy coloring that need not respect the parent. Any desired fixed lower bound on girth can be met by taking $t$ sufficiently large. `subdivide` changes to BFS coordinates by forest normalization.

## 6. Costs, tests and scope

Let $B$ be the explicit graph and query bit length plus two, including vertices. Thus $n,m,r\le B$. Cap precision for a single step as in Section 1. Below the cap $M=O(B^2)$, and the oracle examines $O(n(n+m)M)$ transitions and states across starts. Even keeping linear lists with sequential lookup, full predecessors, $O(B)$-bit arithmetic and dense rows gives a loose $O(B^{20})$ bit bound on the whole single-parent procedure, including all failed calls, elimination, recovery of the conflicting subsystem and checking it. For example there are $O(B^4)$ entries, at most $O(B^4)$ scans of that table per oracle each using at most $O(B^2)$ work per entry, and $O(B^2)$ calls. Larger binary moduli need only the centered test and shortest paths. The Python oracle itself iterates residues as reached and is intended for the capped range. A single fixed-parent test on pinned graphs also fits this bound, directly by the height formula.

For a signed input of length $L$, normalization and padding yield $O(L+1)$ vertices, edges and auxiliary variables and $O((L+2)^2)$ encoded bits, even for sparse original names. If the NAE instance has $v$ variables and $q$ triples, $r=v+3q$. `solve_by_parents` is an exponential control with no unknown exit. Global reversal fixes one sign. A sufficient total bound including validation is $O(2^{r-1}(L+2)^{40})$ bit operations and polynomial space. This is **not** an improvement on direct SAT enumeration. No result here bounds the number of choices to try by a fixed polynomial.

The [replay](winding-experiments.json) includes all 1,100 labeled simple graphs of orders zero through five, 80 seeded nine-vertex pinned graphs, the four paths, scaled YES and NO examples, and signed truth tables including large names. On one triangle gadget 48 vectors pass through length six and exactly 12 through seven. All 52 rejected parents have checked certificates excluding 16 of the 64 choices each after reversal. These exclusions overlap.

Lean checks the edge step, one-bit periodicity, half-sum arithmetic, height reconstruction from the five local tests, descending steps, clause and triangle truth tables, and subdivision arithmetic. Forest normalization, extraction of the tests, search correctness, graph construction, complexity and NP-completeness are written arguments. The implementation is independently replayed, without a Lean extraction theorem.

**Context.** The graph gadget is classical. See [Dell, Husfeldt, Marx, Taslaman and Wahlén](https://arxiv.org/pdf/1206.1775#page=39), following Papadimitriou. [Mertzios and Spirakis](https://arxiv.org/abs/1202.4665) give earlier hardness results at radius two. Compare [winding in surface coloring](https://thomas.math.gatech.edu/PAP/coltrsoda.pdf), [integral cycle bases in periodic scheduling](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.ATMOS.2021.2) and [cycle-offset geometry](https://link.springer.com/article/10.1007/s00454-024-00686-2). The claims submitted here for review concern the simultaneous modular extension, local recovery and depth distinction. All new notes and code in this series were developed with OpenAI Codex under the repository owner's research direction.
