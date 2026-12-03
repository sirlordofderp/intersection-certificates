# Incomparable forbidden regions and joint quadratic targets

A collection of incomparable forbidden regions can be collectively redundant. Recognizing all such redundancies is already coNP-complete for flats of codimension two. Yet some boundaries that need exponentially many incomparable flats have an exact description by one affine guard and one quadratic equation. We give the reduction, quantify this separation for arbitrary projection directions, and implement two ways of recovering a witness without choosing a single feasible slice in advance.

The solver decides the earlier 24-variable obstruction and a version with another independent prescribed equation, including after invertible coordinate changes. A different 24-variable positive input still yields **OUTSIDE**. These results extend the recognized classes. The unrestricted signed-CNF decision theorem remains open. [Code](guarded_projection.py) · [Replay](check_collective_projection.py) · [Recorded results](collective-projection-experiments.json)

## 1. The cost of recognizing collective redundancy

A subsequent general reduction shows that arbitrary SAT can have almost full polar rank in every nonzero output combination. This strengthens the finite obstruction in Section 6. [Rank-padding theorem](HIGH-RANK-PADDING.md)

**Proposition.** Given a named flat $T$ and a family of flats $F_i$ over $\mathbb F_2$, deciding $T\subseteq\bigcup_i F_i$ is coNP-complete even with all of the following promises. Every flat (including $T$) has codimension two, all are pairwise incomparable, their defining normals have Hamming weight at most two, and a point outside the entire union including $T$ can be supplied. For nonempty flats of codimension at most one the problem is polynomial.

**Proof.** A point in $T$ outside every $F_i$ certifies noncoverage. For hardness start with signed 3-SAT with three distinct variables per clause. This usual restriction follows by deleting tautologies, shortening repetitions and padding shorter clauses with all sign choices on fresh variables. Introduce a switch $s$ and an unused bit $e$. For each clause with false-literal bits $u,v,w$, require $g=uv$, $h=gw$ with fresh gates, and forbid $s=h=1$. A false-literal bit is an input coordinate or its complement. For any gate $g=uv$ the violations are the two flats
$$
(u=0,\ g=1),\qquad (u=1,\ g+v=1).
$$
Use the same construction for the second gate. Distinct gate inputs and fresh outputs give rank two everywhere. Set $T=\{s=1,e=0\}$. Remove duplicates. No other flat mentions $e$, so $T$ is distinct. Equal dimension then implies pairwise incomparability. The gates are uniquely determined when their flats are avoided. A point of $T$ avoiding every other flat exists exactly when the initial formula is satisfiable. Setting $s=e=0$, choosing any inputs and filling the gates gives the advertised outside point in polynomial time. For the codimension-one case, avoidance of each forbidden hyperplane is a single complementary linear equation. Intersect these equations with $T$ and test consistency. An ambient-space forbidden flat is handled directly. ∎

Thus an exact general redundancy oracle would itself decide an NP-complete problem in polynomial time if it ran in polynomial time. Sufficient tests for particular redundant families remain available. For instance, the four point flats in the binary plane have independent pairwise descriptions and cover the plane. Row reduction of their quadratic violation indicators exposes the contradiction. Here and below a family of equations may be replaced by any basis of its span because their common zero sets coincide. Subsumption and variable elimination are established techniques in SAT preprocessing. [Eén and Biere (2005)](https://research.chalmers.se/en/publication/115015)

## 2. What an exact projection can require

Let $V=\mathbb F_2^{2r}$ and $q(x,y)=x\cdot y$. Project its zero set by $V\to V/K$ for *any* dimension-$k$ subspace $K$. A forbidden coset is one with no zero of $q$. Write $B(u,v)=q(u+v)+q(u)+q(v)$.

* If $B$ is nonzero on $K\times K$, every coset is feasible.
* If $K$ is totally isotropic, put $s=r-k$. In suitable affine coordinates on the quotient the exact forbidden condition is
  $$
  z=0^k\quad\text{and}\quad a\cdot b=1,\qquad a,b\in\mathbb F_2^s .
  $$
  For $s>0$, an exact cover of the forbidden set needs **$2^s-1$ affine flats**, and an exact unguarded polynomial system for the feasible set needs **maximum degree at least $k+2$**. Both bounds are attained using the quotient variables alone. For $s=0$ every coset is feasible.

**Normal form.** A nonzero polar on $K$ makes the restriction on every coset nonconstant. In the isotropic case $q|_K$ is linear. The constant cosets have representatives $v$ satisfying $B(v,h)=q(h)$ for every $h\in K$. These equations have rank $k$ by nondegeneracy. Their representatives form a translate of $K^\perp$. On the quotient this gives a codimension-$k$ affine guard. Outside the guard the two bit values occur equally often on each coset. On the guard the polar descends to the nondegenerate form on $K^\perp/K$. Summing $(-1)^{x\cdot y}$ first over $y$ gives $2^r$. Hence the sign sum of the descended quadratic on the guard is $2^{r-k}$ after division by the size of a constant coset. In a symplectic basis its quadratic part is $a\cdot b$. Translating $a,b$ absorbs the linear terms. The positive sign of the sum fixes the remaining constant to zero. Choose coordinates $z$ cutting out the guard to obtain the formula above.

**Flat count.** A flat in the forbidden set lies wholly in the guard, and its direction space is totally isotropic for the descended polar, so its dimension is at most $s$. For any dimension-$s$ isotropic direction space, the preceding constant-coset calculation on $\mathbb F_2^{2s}$ gives just one constant coset, of value zero. Consequently a forbidden flat has at most $2^{s-1}$ points. There are $(2^s-1)2^{s-1}$ forbidden points. For each nonzero fixed $a$, the equation $a\cdot b=1$ gives a flat of the requisite size. This also proves attainability.

**Equation degree.** The single violation indicator $\prod_i(1+z_i)(a\cdot b)$ has degree $k+2$. Restrict to a cube with just one free pair $a_1,b_1$ and the $k$ guard bits. Exactly one point is forbidden. Some defining equation must distinguish that point from every other point, where it vanishes. Its squarefree polynomial therefore contains the top monomial on the cube. Restriction to an affine subspace cannot increase degree. This applies to any number of simultaneous equations in those coordinates.

For $r\ge2$ every first one-dimensional projection has $k=1$ and is isotropic. Changing the first direction or linearly reparametrizing the quotient cannot give an exact unguarded quadratic system. Keeping the guard solves the representation problem for this family at every depth. Auxiliary variables, projecting a whole nonisotropic plane, or detecting only one prescribed target have different requirements. The classification uses standard facts about quadratic Boolean functions. [Carlet, *Boolean Functions for Cryptography and Coding Theory*](https://www.math.univ-paris13.fr/~carlet/pubs.html) · [Earlier fixed-coordinate example](QUADRATIC-WITNESSES.md)

## 3. Guarded elimination with a constructive order

Store a violation as $x\in H$ and $q(x)=1$, with $H$ affine and $q$ scalar quadratic. A direction $d$ is private when it changes at most one row's truth value. A **strict** private direction changes that row somewhere. Along such a direction the other constraints agree at both endpoints. The exact projected violation for the affected row is the conjunction of its two endpoint violations. If $d$ changes a guard equality, that conjunction is empty. Otherwise its expression is
$$
x\in H,\qquad B_q(x,d)=q(d)+q(0),\qquad q(x)=1 .
$$
Each step retains at most one guarded row for its parent. Reverse the step by testing its saved row and switching endpoints if necessary. Every other row then keeps its truth value.

The directions translating a nonempty violation set to itself form a computable linear subspace. With $H=a+V_0$, such a direction must belong to $V_0$ and annihilate $B_q(-,V_0)$. On that radical, $q(a+d)+q(a)$ is a linear function of $d$. Its kernel is the stabilizer. Evaluating this derivative on a basis and using Gaussian elimination gives its normals. Empty and constant rows are decided directly. Intersect the stabilizers of all but one row and test a basis against the remaining row. This finds a strict private direction whenever one exists.

**Order independence on a fixed presentation.** Suppose a sequence of private eliminations makes every row constant. Taking any available strict private direction first preserves the existence of such a sequence. Indeed, existential saturation along translations commutes, and saturation preserves invariance under every other previous stabilizing translation. Apply the original sequence to the newly saturated family, skipping directions that have become invisible. The final rows are still constant. Each strict step increases the dimension of the common stabilizer. Thus at most $n$ steps suffice. This is a polynomial recognition and lifting theorem for an unbounded class.

On a stall, the implementation changes the row basis. With guard codimension $c$ and quadratic degree $e$ **on the guard**, a violation function has degree at most $c+e$. To see this, extend the restricted polynomial in affine coordinates for the guard and multiply it by the guard indicator. If $c+e\le2$, interpolation recovers the full violation function as an ordinary quadratic. Row-reduce these quadratics, and separately reduce higher-degree rows with any one common guard. This replaces their violation bits by linear combinations with the same common zero set. It preserves every previous common stabilizer, so the same strict-growth bound controls repeated switches. A stalled switch either gives a strict step, a decision, or an inconclusive exit. A different switching schedule might expose more directions.

## 4. Target-specific decisions on products

Let $F:\mathbb F_2^n\to\mathbb F_2^m$ be quadratic and $t$ prescribed. Two finite tests use local model sets without selecting a single local solution prematurely.

**One remaining bit.** Guess an output line $\langle c\rangle$ from zero, the output coordinate vectors and the nonzero linear and quadratic coefficient vectors. Work modulo that line. Join input variables in each surviving monomial and join monomial supports whose coefficient vectors lie in a common fundamental circuit of a greedy column basis. Distinct resulting blocks have independent output spans: all coefficients are linear combinations of basis vectors in their own block. Decompose the required output $t+F(0)$ in that basis, obtaining one required local value per block. A nonlocal monomial with coefficient in the hidden line supplies $c$ itself whenever that coefficient is nonzero. Recovery is guaranteed whenever a tested line yields local cubes within the stated budget.

Enumerate genuine local models of those local equations. On their product only the bit along $c$ can vary. Choose one model per block as a base. Try all genuine one-block replacements. From each block choose genuine model differences spanning all its model differences, then try all two-block replacements using these representatives. If all tests miss the target, every single increment from the base is zero and each cross-block polar is zero on spanning representatives. Bilinearity makes it vanish on the entire cross product of their spans. The quadratic expansion about the base now gives the same value for every model combination. This proves both possible decisions and supplies an actual witness in the positive case. It does not require enumerating the product of local model counts.

**Several remaining bits.** For a partition, retain every linear combination of output equations supported in each block. In fact, a local assignment passes precisely when its contribution plus $F(0)+t$ belongs to the span of the coefficients of monomials not contained in that block. Such tests are necessary for every original solution. A second construction uses low-scope input rows to produce local tables. In either case evaluate the full target on the resulting product.

Choose a base in each table. The indicators of the other choices, together with the constant, are a basis of functions on that table. Products of these bases are a basis on the product. Quadratic increments at single choices and pairs from distinct blocks determine every output equation there. Multiply the indicator factors $1+F_j+t_j$ using these coordinates. Incompatible local choices multiply to zero, repeated choices are idempotent, and duplicate terms cancel in $\mathbb F_2$. If the final expansion is empty the target is impossible. Otherwise take an inclusion-minimal supported monomial and fill unused blocks with their base choices. Exactly this term survives, yielding a genuine witness. For small products direct enumeration is also exact. All intermediate expansions and failed trials are charged.

An unbounded example has equations $x_{2i}x_{2i+1}=1$ for every $i$. The anchored product is one monomial throughout, even though all coordinates must change from the zero base. In the other direction, a unique solution with $n/2$ zeros has $2^{n/2}$ monomials in a zero-base singleton chart: expand its point indicator. Invertible linear systems already realize this obstruction. Sparsity depends on how the target and the coordinates are represented.

**Finding hidden local equations.** We extract the essential linear forms of scalar output combinations from their translation stabilizers. Group these dual spaces by fundamental circuits and complete a dual basis. This gives candidate input partitions in undisclosed linear coordinates. Alongside single and paired output equations, use a deterministic radical probe. Let $A=n+m+2$ and let $D$ be any fixed input subspace of dimension $w=\min(n,\lfloor\log_2 A\rfloor+1)$. For every nonzero $h\in D$, find
$$
K_h=\{\lambda:\lambda B_F(h,-)=0\}.
$$
Enumerate a kernel only if its size is at most $A^2$. When none is skipped, the search finds every nonzero scalar combination with polar rank below $w$. Indeed, restriction of a linear map of rank below $w$ to $D$ has a nonzero kernel direction. Direct rank checks then filter the candidates. The certificate works in arbitrary coordinates. Some inputs have oversized kernels, and finding low-rank combinations alone does not guarantee a useful product decomposition.

## 5. Full cost of these attempts

All bounds below are deterministic upper bounds on bit operations with explicit active coordinates and binary field elements. They include trials ending in OUTSIDE, which supplies no decision about satisfiability.

* For $p$ initial canonical guarded rows put $U=n+p+2$. A guard has at most $n$ normals. Stabilizer construction uses binary elimination on $O(n)$ masks of $n$ bits and direct evaluations of degree-two polynomials. A private-direction search uses at most $p$ eliminations on at most $np$ normals each. A switch uses $O(pn^2)$ interpolation samples and elimination on $O(n^2)$-bit coefficient rows. Accounting for scans of pivot tables, sorting, copying and at most $n+1$ rounds fits $O(U^{12})$. The history saves at most $n$ guarded rows and directions. Reading and canonicalizing longer noncanonical input guards additionally costs a polynomial in their explicit length.
* For a quadratic target put $C=A^3$. The one-bit test considers $O(A^2)$ lines, each with $O(A^2)$ monomials and a basis of at most $m$ labeled columns. It admits only partitions with total local cube size at most $C$. The local differences retained across blocks have total rank at most $n$. At most $n^2$ additional cross-block tests follow.
* There are $O(A)$ scope thresholds, dual rank cutoffs per discovery method, and contiguous block widths. Radical discovery visits fewer than $2A$ nonzero directions, considers at most $2A^3$ kernel members, and filters each by binary elimination. Each admitted chart has at most $C$ local cube entries. Direct enumeration admits at most $C$ combinations. The anchored method admits at most $C$ single and pair observation slots. Per factor it admits at most $C$ input terms and $C(m+1)$ attempted joins. Each transient term uses at most $C$ bits. Even pessimistically scanning the entire transient table per join, all these costs, coordinate interpolation, chart construction, sorting and witness recovery fit $O(A^{25})$ bit operations and polynomial space. Exponential-sized *numbers* used only to compare budgets have $O(n+\log A)$ bits.
* For the signed compiler, $n+m=O(L+2)$ for explicit original length $L$, and at most $O((L+2)^2)$ budgeted flats reach the guarded residual. This adds at most $O((L+2)^{24})$ there and $O((L+2)^{25})$ on the full quadratic fallback. The [prior signed analysis](SIGNED-BOUND-AUDIT.md) gives $O((L+2)^{28})$ for the rest. The same loose polynomial therefore bounds the combined signed **three-outcome procedure**. Correct positive and negative outputs have their usual meanings. Proving that one always occurs is a separate mathematical obligation.

## 6. Falsification and verification

| Input and test | Replayed result |
|---|---|
| All 51 nonempty affine guards on three bits, all 128 scalar quadratics, all seven nonzero directions | All 45,696 projected rows match both-endpoint truth tables. Stabilizer membership matches translation of the full truth table. |
| Every subspace in four and six dimensions, including noncoordinate subspaces | Direct fibers agree with the predicted empty boundary or forbidden count on all 67 and 2,825 subspaces respectively. On all 395 nonempty boundaries, polynomial evaluation matrices independently confirm the obstruction to lower-degree equation systems. |
| 320 seeded three-bit systems | Greedy private-flag recognition agrees with exhaustive ordering. The solver gives 21 positive, 3 negative and 296 inconclusive answers. |
| 180 seeded six-bit quadratic maps with restricted products | Full product enumeration gives 130 positive and 50 negative targets. The joint indicator agrees on every case. The unrestricted one-line test agrees with a separate full-cube oracle on the same maps. |
| Original 24-variable, 15-output guarded-slice miss, target 21802 | Witness **5613978**, from two local 12-bit cubes, 8,192 local assignments in total. |
| Same problem with one additional prescribed bit excluding that witness | Witness **6051164**. Six five-model local tables, 1,396 peak retained terms. |
| Two-target example after an invertible affine input change and output shear | Witness **4894390**, lifting to **13478349** in the original coordinates. Two 57-model tables. |
| Same affine input change with a dense invertible output recombination | Witness **15144079** in the mixed coordinates. Radical probing exposes six four-bit blocks. All recovered witnesses pass the original target. |
| Different dense quadratic system, 24 variables and 18 outputs, seed 40 | The full solver returns **OUTSIDE**. Input mask **11718426** evaluates to **211615** by an independent monomial sum. All 63 probe kernels were affordable. The only three nonzero candidates each have polar rank 22. Consequently **no nonzero scalar output combination has polar rank below six**. |

The final row is a counterexample to completeness of the full **quadratic** entry point. It does not establish a failure of its current signed-CNF entry point. A polynomial reduction in the other direction is available: introduce an AND gate for each quadratic monomial and chains of binary XOR gates for each required output. Encode each AND by three clauses and each XOR by four, and constrain the final output. Each input has a unique consistent gate extension. For $m$ outputs and $n$ inputs, $O((m+1)(n+1)^2)$ gates and clauses suffice, with logarithmic-size indices. This shows that dense systems can be exact projections of compact signed formulas. The solver can operate on those gates in a different order, so a failure after projection need not recur on that presentation.

Eight Lean statements check the product polar invariant, private joint lift, preservation of private flags, guarded endpoint identity, inner-product fiber, minimal surviving monomial, radical probe dimension argument and missing-corner degree obstruction. The complete normal-form classification, covering reduction, order-recognition argument, Python correspondence and bit counts above have written proofs. Historical priority and independent mathematical review remain open. [Lean statements](QuadraticWitness.lean) · [Project verification record](../verification.json)

Run the targeted replay with:

    python -B research/check_collective_projection.py

Run the complete pinned build, axiom audit and suite comparison with:

    python verify.py --report verification.json

**Next proof obligation.** Find an operation driven by all prescribed outputs that makes progress even when no low-rank local equation is available, or show why the structure of signed compiler gates guarantees a different progress step. It must preserve an original witness whenever one exists, justify a negative answer, and charge every failed attempt and every reconstruction. The positive dense instance above tests the first route. Signed compiler outputs with growing incomparable boundaries test the second. Neither a count of geometric directions nor success on these individual instances supplies that theorem.
