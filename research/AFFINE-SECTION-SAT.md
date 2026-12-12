# Prescribed inverses, shared switches and signed SAT

These results separate three tasks. A restricted family of affine inverses can be searched deterministically in polynomial time. Allowing *all* affine inverses under a single pin encodes arbitrary SAT, even when a quadratic inverse is supplied. For signed SAT itself we have a complete solver with a remaining exponential term, and a family explaining why even many independent linear tests can miss the issue.

[Section algorithm](parity_sections.py) · [Pin compiler](affine_section_sat.py) · [Experiments](principal-parity-experiments.json) · [Projection replay](check_syndrome_projection.py) · [Projection results](syndrome-projection-experiments.json) · [Lean](PrincipalParity.lean)

## 1. One parity inside a hidden paired system

Use the promise from [Paired sections](PAIRED-SECTION.md). The map is given after unknown invertible affine input and output changes. In suitable coordinates its $m$ outputs on $2m$ bits are
$$
              F_i=x_i y_i+(Ay)_i+Q_i(x)
$$
with arbitrary binary $A$ and Boolean quadratics $Q_i$. We want an affine formula $s(t)$ satisfying $F(s(t))=t$ and $\lambda(s(t))=b$ for every $t$, with a supplied linear form $\lambda$. Let $B$ be the polar form of $F$. The earlier mixed-minor algorithm recovers the output axes $q_i$ up to permutation. Define
$$
 U_i=\{v:B(v,-)\text{ takes values in }\langle q_i\rangle\}.
$$

**Theorem.** In polynomial time one can decide and construct such a section among images of the form $z+\langle v_1,\ldots,v_m\rangle$ with one nonzero $v_i\in U_i$ per output axis. This statement allows all choices of the directions simultaneously.

**Proof.** Shear $y_i$ by a linear form in $x$ to remove terms $x_i x_j$ from the quadratic part of its own row. All other changes are affine. Testing at the $x_j,y_j$ axes of every other row now forces both corresponding coordinates of $v_i$ to be zero. Thus $U_i$ is contained in the $i$th plane and contains its $y_i$ axis. Intersect with $\ker\lambda$. There are zero, one or three nonzero choices, found by linear algebra. Zero rules out the class.

Write $B(v_i,-)=q_i f_i$. The nonzero form $f_i$ is supported on its plane and kills $v_i$. Distinct directions from different planes have zero mutual polar. On a plane the restriction of $\lambda$ either vanishes or equals $f_i$ since both kill $v_i$. If there are three choices, the restriction vanishes. Hence $\lambda=\sum c_i f_i$ for a fixed binary vector $c$ independent of the choices. Compute $c$ on any initial choice. Put $d_i=f_i(z)$. All choices of $d$ can be lifted since the forms are independent. The increments at the base are
$$
               F(z+v_i)+F(z)=F(v_i)+F(0)+d_iq_i .
$$
One column option per $(v_i,d_i)$, paired with the unit column $e_i$ in another representation, gives two binary matroids. A common basis picks exactly one per plane with invertible increments. The label is $c_i d_i$. Ask for total parity $b$ using [prescribed common basis](PRINCIPAL-PARITY.md#4-rank-one-switches-and-common-bases). Solve for $z$ and invert the increments to translate and linearly parametrize the right inverse. This proves both directions. The implementation rechecks mutual polars, increments, the pin and the particular requested output. The earlier direction finder costs $O((2m+m+2)^{18})$ bit operations as analyzed there. There are at most $6m$ column options, so using the dimension bounds of the binary algorithm gives a loose $O((L+2)^{25})$ total bound for explicit length $L$.

**Why the class matters.** In zero-based coordinates take
$$
 F=(x_0y_0+x_1x_2,\ x_1y_1+y_0,\ x_2y_2),\qquad x_0=0.
$$
The direction in plane zero must be $y_0$, whose increment is confined to output one. Plane one has only $y_1$ available, also confined to that output. Yet $x=(0,t_0,1)$ and $y=(t_1,0,t_2)$ give an affine section. The algorithm reports `OUTSIDE` for its own failed search. Even failure to find *any* affine section would not refute a target.

## 2. A quadratic inverse can be easy while an affine inverse encodes SAT

**Theorem.** Deciding whether a binary quadratic map has an affine right inverse in the hyperplane $x_0=0$ is NP-complete, even on the paired family above with a supplied degree-at-most-two right inverse in that very hyperplane. An arbitrary affine section, including one mixing every target coordinate, recovers a model of the source. This is a decision about the degree of a formula valid for **all targets**. The constructed instances always have a pinned preimage of any single target.

Take nonempty signed clauses $C_1,\ldots,C_k$ with $k\ge1$. For purposes of reduction an empty clause can be replaced by two contradictory fresh units and an empty conjunction by a fresh tautology. Use a pair $x_i,y_i$ at each of the following positions.

* A root indexed by zero.
* One position per occurrence, grouped by clause into layers $L_1,\ldots,L_k$.
* A separate position $s$ for every pair of opposite literal occurrences $i,j$.

Let $m$ count the positions and $S_r=\sum_{i\in L_r}x_i$. Output $x_i y_i$ at every position, plus the indicated term.

| Position | Extra term |
|---|---|
| Root | $S_1$ |
| Occurrence in $L_r$, $r<k$ | $S_{r+1}$ |
| Last occurrence layer | $y_0$ |
| Conflict position $s$ for $i,j$ | $x_i x_j$ |

All extra terms have the paired form. The polars are independent with zero common radical by their private pairs, and each row has polar rank at most four. Unpinned, taking every $x_i=1$ makes the map in $y$ triangular with diagonal one.

**A pinned inverse on every instance.** Set $x_0=0$. Choose a leader in each layer. Set each leader's $y$ to zero, and set every other nonroot $x$ to one. The root output fixes the first layer sum. Each leader output except the last fixes the next sum. Thus each leader $x$ is the preceding distinguished output plus the parity of its nonleader count. The last leader output gives $y_0$. At a nonleader occurrence the needed $y$ is its target plus its own leader's target. At a conflict position it is $t_s+x_i x_j$. This supplies a quadratic inverse without solving the source. If the leaders have no complementary pair, the products contain at most one varying factor and the entire inverse is affine. A source model supplies such leaders by picking a true literal in each clause.

**Converse for unrestricted affine sections.** Write $X_i,Y_i$ for the linear parts of the input coordinates on an arbitrary pinned affine section. Their joint map is injective because the section is a right inverse. Call $i$ active when $X_i\ne0$. On the common kernel of all $X_j$, each active $Y_i$ vanishes. Indeed the polar identity of row $i$ at directions $t,u$ with all $X_j(t)=0$ reduces to $X_i(u)Y_i(t)=0$, and $u$ is arbitrary. Keep $X_i$ at active positions and $Y_i$ elsewhere. This packed linear map has trivial kernel by the preceding observation and joint injectivity. Its domain and codomain both have dimension $m$, so it is onto.

If opposite occurrences $i,j$ were both active, take directions mapping to the packed unit vectors $e_i,e_j$. On them $X_s$ vanishes, but the polar of $x_i x_j$ is one. The conflict equation is impossible. This exclusion uses a separate position for each conflict and does not assume a particular inverse construction.

Every layer has an active occurrence. Otherwise let $L_r$ have none. Take the prefix of the root and all $p$ occurrences strictly before $L_r$. Its $p+1$ outputs depend on at most $p$ independent bits on the section. In fact, on each earlier occurrence row the extra term is affine, so the polar of its product vanishes. This makes $X_i,Y_i$ linearly dependent, hence that pair takes at most two values. The root product vanishes by the pin, the $r$th sum is constant, and no earlier row uses $y_0$. Consequently the prefix takes at most $2^p$ values, contradicting a right inverse on all targets. Choosing an active occurrence in each layer now gives consistent literals and a source model.

**Size and verification.** For total source length $L$ there are $O((L+2)^2)$ pairs. Coefficients, the explicit quadratic inverse and the affine certificate have polynomial descriptions, even as dense arrays. A candidate affine inverse is checked at zero, all units and all weight-two vectors. Substitution leaves degree at most two, so these evaluations determine the identity exactly. The same compiler and a direct source check give polynomial-time witness recovery. Even with dense $O(m^3)$ coefficients and a full scan per indexed access, $O((L+2)^{30})$ bit work suffices for construction, certificate checking and either witness conversion, **excluding discovery** of the affine certificate. The signed reduction and membership argument are written proofs. Lean checks `pack_surjective` and `conflict` under the stated injectivity and polar hypotheses.

## 3. One forbidden group label versus one required label

There is a particularly small representation of the remaining SAT problem. Use one switch $x_i$ per literal occurrence, carrying the truth value of its variable. For each clause use its cyclic permutation matrix plus the diagonal of false-literal indicators, $1+x_i$ for a positive occurrence and $x_i$ for a negative one. The determinant is
$$
                       1+\prod_{i\text{ in clause}}\text{false}_i .
$$
Only the cycle and the identity can contribute, and the same expression holds for a singleton. Take the direct sum of these blocks. Call it $B(x)$. It is nonsingular exactly when every clause passes on the occurrence word. Each switch is one diagonal rank-one update.

For each variable tie its first occurrence to every other occurrence by recording their XORs. Call the resulting vector $Dx$ the discrepancy. Then arbitrary signed CNF asks whether
$$
                         \det B(x)\ne0,\qquad Dx=0. \tag{1}
$$
The code also handles zero clauses using the empty determinant, and an empty clause by appending a zero row and column. The matrix order is at most the occurrence count plus one. A successful word gives a model by reading first occurrences and checking every signed clause.

Equivalently form two column representations with **two options per occurrence**. The first has identical copies of each unit column. The second has the two versions of column $i$ of $B(x)$ at $x_i=0,1$. Label the two options $0,D e_i$ respectively in the elementary abelian group of discrepancies. The second representation has full row rank since each nonempty clause is separately satisfiable on independent occurrences. Handle an empty clause beforehand. A common basis of label zero is precisely (1). This proves NP-completeness of **hitting zero** in growing binary label dimension, even in this setting. In contrast [the lattice theorem](PRINCIPAL-LATTICE.md) decides **avoiding zero**. If every clause has length at least two, the occurrence assignments satisfying the independent clauses generate all integer coordinate differences. Within each clause a different literal can be kept true while flipping the chosen bit. Thus even the entire difference lattice in occurrence coordinates is $\mathbb Z^N$ on both satisfiable and unsatisfiable examples, with $N$ occurrences.

Another encoding uses two simultaneous rank-one pencils. For the occurrences of each variable, take the identity column on switch zero and the preceding cyclic unit column on switch one. Exactly the constant settings give a permutation, since a cyclic transition from zero to one repeats a column. Combine all variables into one block matrix. Simultaneous nonsingularity with $B(x)$ is equivalent to (1). Their direct sum uses switches of rank at most two. Hardness of repeated-variable and simultaneous completion is established literature, including [Harvey, Karger and Yekhanin](https://people.csail.mit.edu/nickh/Publications/MatrixHardness/MatrixHardness.pdf). We use the explicit construction for the fiber comparison and the solver.

## 4. An obstruction to low-dimensional discrepancy tests

**Projection theorem.** Suppose no clause uses a variable twice, $N$ is the total number of occurrences and $\sum_C 2^{-|C|}=1$. Let $m_j$ be each variable's multiplicity. Restrict the individually satisfying occurrence words by any consistent affine system of $q$ independent binary linear equations on $Dx$. If
$$
                        q < \sum_j\lceil m_j/2\rceil ,
$$
some word always remains. In particular every such projection of discrepancy space is full, whether or not the source has a model. A satisfying occurrence word for the projected test is constructible in polynomial time. It may have nonzero residual discrepancy.

**Proof.** Pull the equations back to occurrence coordinates. They have rank $q$ because the rows of $D$ are independent. On the resulting nonempty affine space sample uniformly. Whole-variable flips lie in its direction space, so the bits of any one clause are jointly uniform. Its failure event has measure $2^{-|C|}$. If there is no satisfying word, the failure events cover, and the mass equality forces them to partition the slice.

Write the slice as $z+U$ and view each occurrence coordinate as a linear functional on $U$ plus a constant. Two occurrences of different variables have different linear parts, as witnessed by a whole-variable flip. Fix one occurrence $i$ of variable $j$. The sign character $(-1)^{x_i}$ has expectation zero. Its integral over the failure event of the clause containing $i$ is nonzero since it is fixed there. Thus another failure event must also give a nonzero integral. On an affine space cut out by fixing a clause's bits, this is possible only if the linear part of $x_i$ belongs to the span of the clause's coordinate functionals. Otherwise translation in the direction kernel toggles its sign. Testing the putative expansion on each whole-variable flip forces it to be exactly the functional of the occurrence of $j$ in that other clause.

Thus every distinct occurrence functional of variable $j$ occurs at least twice. There are at most $\lfloor m_j/2\rfloor$ such functionals. All occurrence functionals span $U^*$, giving
$$
            N-q=\dim U\le\sum_j\lfloor m_j/2\rfloor .
$$
This contradicts the assumed bound. The proof also covers variables used once.

**Unbounded family.** On $r\ge2$ variables use all $2^r$ signed clauses of width $r$, one per forbidden assignment. The result is unsatisfiable. Replace the last clause by another copy of the first to obtain exactly one assignment. Occurrence order and $D$ are unchanged. In both cases every independent projection of rank below $r2^{r-1}=N/2$ is full. Even adaptive access to only the yes/no answers for such queries cannot distinguish this pair. The explicit signs, higher-dimensional tests or returned witnesses can contain additional information. This is a limitation on that query model, not a lower bound on general SAT.

**How the solver bypasses the example.** For any affine slice count each failure event by Gaussian elimination. If the sum of counts is below the slice size there is a witness. At equality a pairwise disjoint family covers, proving UNSAT. Otherwise choose a pair of events $A,B$ with nonempty intersection. On the slice and every further restriction $T$, the number of successes is at least
$$
             |T|-\sum_C |T\cap E_C|+|T\cap A\cap B|.
$$
The estimate is positive initially and additive across a binary split. Keep a positive child at every step and read off the word at the end. In the strict case omit the correction. This is a direct conditional-count argument related to the [earlier union bounds](TAIL-COVERS.md). More generally `count_slice` needs only the count condition and handles repeated variables by measuring their actual events. Larger mass passes to the complete determinant solver.

## 5. Complete algorithm and the exponential cost

`solve_occurrences` applies the count test with all ties, then `affine_pencil` if needed. For an arbitrary rank-one switch pencil with simultaneous parity equations:

1. Find an invertible setting and basis for the affine hull of all invertible settings by [the binary algorithm](PRINCIPAL-PARITY.md). Absence of a setting decides UNSAT.
2. Restrict the pending affine equations to this hull and reduce them. Inconsistency refutes the instance. Effective rank zero accepts the initial setting. At effective rank one, any original equation nonconstant on the hull suffices, since all nonconstant restrictions are identical there. Use the prescribed-parity solver.
3. For larger rank parametrize the **entire** compatible slice of the hull. Substitution adds a constant matrix and one change matrix per free coordinate. Drop zero changes and keep all rank-one changes as independent switches. Enumerate just the $h$ coordinates with changes of rank at least two. At each setting rank-one augmentation is complete on the others. Restore the original word by the affine parametrization. Every possible witness was in the slice. Conversely every nonsingular setting returned within it satisfies the original tests.

This gives a conservative $O(2^h(L+2)^{25})$ bit bound and polynomial space, where $L$ is explicit input length. All matrix orders, variable counts and the number of ties are $O(L+1)$ on signed inputs with names compressed. Building masks, treating signs and checking the model require only polynomial scans. Counting uses at most $O((L+2)^2)$ Gaussian counts on $O(L+1)$ rows, with counts of $O(L+1)$ bits. The hull and each switch call fit the binary bound with linear working dimensions. Gaussian parametrization, matrix ranks, rank-one factorizations and recovery fit within the displayed allowance. Stream the patterns with an $h$-bit counter. No solution list is stored.

**Worst case for this implementation.** Use $s\ge2$ disjoint copies of the eight signed triples on three variables. The total failure mass on the tied space is $s$, so the preliminary count test passes to the determinant routine. Before ties the affine hull is full by the single-bit differences in Section 3. The tied space has dimension $3s$. Every nonzero change in it flips at least eight diagonal entries, so *every* basis of this space gives $h=3s$. No pattern works. The algorithm visits $2^{3s}$ patterns even though a component decomposition could easily refute this example. This establishes failure of a universal polynomial bound for this procedure. It does not exclude another method. In the recorded control `affine_pencil` is called directly even for one copy, which the combined solver handles by counting.

## 6. Evidence and attribution

The [main replay](check_principal_parity.py) checks 256 disguised pins and 45 cases with two-dimensional private spaces, the six-bit miss, 186 signed inputs, 19,632 occurrence words and 1,215 leader selections. On contradictory units it enumerates all 55,296 possible choices of images of zero and the four units satisfying the pin and the corresponding output tests. None extends to an affine inverse. The [projection replay](check_syndrome_projection.py) checks all 2,825 row spaces and 26,387 affine queries per formula on two variables from the full discrepancy images. It separately tests recovery on every negative case, a sample of positive cases and wider slices. Both images contain 58 of 64 values, with opposite answers at zero. These are finite cross-checks. The counting argument, projection theorem and reductions have written proofs. The Lean scope is stated in Section 2 and [the matrix note](PRINCIPAL-PARITY.md).

This is AI-assisted work for intersection-certificates. The counting and interpolation tools are standard. The specific reductions, projection obstruction and combination with hidden pairs are offered for review. No priority claim is made.
