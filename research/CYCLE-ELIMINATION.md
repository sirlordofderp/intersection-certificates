# Exact elimination of alternating cycle blocks

[Lean criterion](CycleElimination.lean) · [Solver and signed compiler](cycle_elimination.py) · [Independent replay](check_cycle_elimination.py) · [Recorded results](cycle-elimination-experiments.json) · [Verification record](../verification.json)

## 1. A projection with just one forbidden flat

Let $n\ge 6$ be even. Indices are cyclic starting at zero. On private bits $x_i$ impose the $n$ clauses
$$
 (x_i\ne a_i)\ \lor\ (x_{i+1}\ne b_i)
$$
and two further clauses, one on each alternating side. Each side requires **some** $x_i\ne c_i$ on that side. All $3n$ forbidden bits are arbitrary. Define
$$
 d_i=b_i+a_{i+1},\qquad h_i=1+c_i+a_i
$$
over $\mathbb F_2$. Define the affine discrepancy vector of length $2n-1$ by
$$
 r(a,b,c)=\left((1+d_i)_{0\le i<n},
           (h_i+h_0+(i\bmod 2))_{1\le i<n}\right).
$$

**Theorem.** A private assignment exists exactly when $r\ne 0$. On success a word can be recovered using at most $1+n^2+\binom n2$ candidates. The linear part of $r$ has full row rank. Thus all infeasible signings form one affine flat of dimension $n+1$. There are exactly two infeasible targets out of $2^{2n}$ modulo variable complementation, or $2^{n+1}$ unsatisfiable signings out of $2^{3n}$.

This pattern meets the independence hypothesis in [Wide targets](WIDE-TARGETS.md). Omit two clauses and match the rest to distinct variables. With both side clauses gone, match cyclically. With one edge gone, match the path edges to leave any chosen vertex free for the remaining side. With two edges gone, match each of the two path components to leave one free vertex in each, choosing opposite parities. This works even for an isolated vertex since the other component then contains both parities. A path can leave any specified vertex free by matching each edge to its endpoint farther from that vertex. The side widths grow as $n/2$, so the general list bound need not be polynomial here.

## 2. Why the criterion is exact

Complement individual variables by writing $y_i=1+x_i+a_i$. The edges become
$$
 y_i=1 \ \Longrightarrow\ y_{i+1}=d_i.
$$
The side clauses forbid the restrictions of $h$ to the two sides. An edge with $d_i=0$ is called a break.

If every edge transmits a one, the only possibilities are the two constant words. Both are excluded exactly when one side forbids all zeros and the other all ones. That is precisely $r=0$.

Suppose some edge breaks. The zero word works unless one side, say $A$, forbids zero. Write $B$ for the other side. We want a nonzero $A$ and must avoid one prescribed pattern on $B$.

* If $B$ also forbids zero, a transmitting edge immediately followed by a break allows two adjacent ones and zeros elsewhere. Such a transition exists if any edge transmits. If all break, take two nonadjacent vertices on opposite sides. Length at least six guarantees such a pair.
* If $B$ allows zero and a break starts in $A$, put a single one there.
* Otherwise all breaks start in $B$. For each break put ones on its starting vertex and the preceding $A$ vertex. Two different breaks give distinct $B$ patterns. If there is only one break, we can also use **four** consecutive ones ending there. These alternatives have different $B$ patterns, so one succeeds.

The argument works with the sides exchanged. Every witness used is zero, a cyclic interval of ones (possibly the full cycle), or a pair. This proves the reconstruction bound. The restriction on length matters. On four vertices with all edges breaking and both sides forbidding zero, every opposite-side pair is adjacent. There is no model even though the discrepancy is nonzero.

For any desired flags $(e_i,z_i)$ in the two parts of $r$, set $a=0$, $b_i=1+e_i$, $c_0=1$ and $c_i=1+(i\bmod2)+z_i$ for $i>0$. This affine right inverse proves full row rank. Alternatively $(d,h)$ are complete coordinates modulo the $n$ independent variable complements since one can set $a=0$ uniquely. There are two possibilities for alternating $h$ and only one for $d$ on the zero fiber. This proves both counts.

**Formal scope.** [CycleElimination.criterion](CycleElimination.lean) proves the equivalence for normalized edges and arbitrary forbidden patterns on the two sides. A permutation $s$ steps from one even vertex to the next. `OnCycle` says that every inhabited forward-closed set is full. The assumptions $s(i)\ne i$ and $s^2(i)\ne i$ hold for a single cycle on at least three even vertices. The first and second edge flags of each pair are `p` and `q`. `mixed` and `side` handle the break cases. Instantiation on cyclic indices, normalization, the affine rank count, runtime and correspondence to the code above are written arguments.

## 3. Shared variables and unrestricted signed SAT

Now take any number of these blocks, disjoint in their private variables. Allow the raw forbidden bits of each block to be **affine functions of the same $q$ controls** $u$. Composition yields one vector $r_j(u)$. Eliminating all the private bits is exact:
$$
  \exists\ \text{private words satisfying every block}
  \quad\Longleftrightarrow\quad
  \forall j,\quad r_j(u)\ne0.
$$
Each private witness can be reconstructed independently after fixing $u$. Row reduction of $r_j(u)=0$ produces a forbidden affine flat, possibly empty or the full control space.

**Converse construction.** Every disjunction of at most $2n-1$ affine truth bits is the exact projection of a single block. Pad the vector of truth bits by zeros and use the affine right inverse above. In particular *every signed 3-CNF* is the projection of blocks with just six private bits each. More generally `signed_cycles` assigns one control per distinct variable and uses literal truth flags $u_i$ or $1+u_i$ in occurrence order. For a clause of length $\ell$ choose the smallest even $n\ge6$ with $2n-1\ge\ell$. An empty clause produces the zero vector and a contradiction. Repetitions and both signs of a variable are allowed. There is no promise on the source formula.

Thus unbounded sharing of affine controls already carries unrestricted SAT. The compiled problem is a system of affine clauses, since a comparison with an affine right-hand side is itself an affine test. Even when every block is easy to eliminate, projecting the constructed examples recovers the source constraints. Any complete polynomial method for these coupled instances would transfer to arbitrary SAT. This reduction gives no lower bound on unrestricted algorithms.

## 4. A deterministic two-sided regime

Let $F_j$ be the nonempty forbidden flats. Let $D=2^q$ and $S=\sum_j|F_j|$, **including repetitions**. If $S\le D$, the following procedure decides SAT and UNSAT in polynomial time.

1. If $S<D$ there is a feasible control. Preserve strict positivity of the size of the current slice minus the sum of its intersections with the flats. That quantity adds across the two children when fixing a bit.
2. If $S=D$ and all flats are pairwise disjoint they partition the cube. Report UNSAT.
3. At equality with any overlap, add the size of one pairwise intersection inside the slice to the lower bound. This is valid pointwise and again additive. It starts positive, so the same recovery works.

The implementation [`avoid_flats`](shared_targets.py) deduplicates flats and can use a forest of overlap corrections. At equality, duplicates alone suffice for a strict bound after deduplication. With no duplicates a single overlap suffices. Therefore a failed test here really implies UNSAT. This interpretation is valid only with the mass premise. If $S>D$, `solve_cycles` uses an exact fallback that streams the $2^q$ control words. Each positive result is lifted and checked against every original block. The signed replay separately checks source clauses.

**Cost.** For explicit input length $L$ use $M=L+2$, counting the controls explicitly or renumbering distinct used identifiers. In the original or compiled representation the total private dimension is $O(M)$ and $q=O(M)$. Reading and renumbering, constructing dense columns of the affine right inverse and evaluating $r$ on the constants and their $q$ changes use at most $O(M^5)$ bit work. Each reduced flat needs $O(M^2)$ bits, and each rank computation uses $O(M^3)$ elementary binary operations. At most $O(M^2)$ initial pair counts, $O(M)$ bit steps using $O(M)$ counts each, and polynomially many comparisons on $O(M+\log M)$-bit numbers suffice. Recovery tries $O(M^2)$ words in total and each check takes at most $O(M^3)$ bit operations. The data, including all intersection tests and lifts, fit in $O(M^6)$ bits. Allowing even a full storage scan per indexed access and elementary integer operations, $O(M^{25})$ bit work suffices for compilation, the mass regime, recovery and validation. In general the bound is $O(2^q M^{25})$ and space is polynomial. The exponent is a generous written upper bound. A large $q$ can still force exponential work.

## 5. Unbounded deficiency and adversarial checks

For every height $t\ge1$, use a full binary tree with one distinct control at each internal vertex. Each of the $2^t$ leaf clauses forbids the bit choices on its path. Exactly one path is followed by any assignment. These flats are disjoint and have mass one in total, so the instance is UNSAT. Replacing the last clause with a copy of the first leaves an uncovered path at the same total mass, making it SAT. Encode the clauses by the construction in Section 3.

For $k=2^t$ blocks there are $k-1$ controls, $\sum n_j$ private bits and $\sum n_j+2k$ clauses. The entire family therefore has rank deficiency at least $k+1$ by dimension alone. The polynomial branch handles both answers for all heights. At height seven, 128 six-cycles give 895 variables and 1,024 clauses. The replay verifies both answers on the counting branch. The tree was chosen as an explicit stress test. Its simple source formulas do not imply that all high-deficiency inputs are easy.

The [independent checks](cycle-elimination-experiments.json) compare the theorem with exhaustive private search for all 4,096 normalized targets at length six and all 65,536 at length eight. Both lengths have exactly two bad targets. All 2,048 flags at length six round-trip through the right inverse. For 250 generated signed formulas the tests compare the whole projected truth table on the controls with direct evaluation, check the final decision, and verify recovered words. Of these, 149 used the exponential fallback.

This is AI-assisted work for intersection-certificates. The cycle elimination and the reduction are offered for review without a claim of priority. The final obstacle is simultaneous avoidance of the forbidden flats at arbitrary overlap, or an alternative method acting on the original input. Polynomial private elimination alone does not bound that work.
