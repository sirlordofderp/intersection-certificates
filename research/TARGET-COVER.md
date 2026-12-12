# Covering exponentially many prescribed SAT targets with a quadratic list

**Result for review.** For $m=n+2$ two-option affine clauses satisfying the independence hypothesis below, a deterministic algorithm produces at most $\binom{m+2}{2}-m$ systems of ordinary binary linear equations. Before the right-hand sides are supplied it also computes a list of at most $2m+3$ exceptional targets out of $2^{m+2}$. For every other target it recovers an assignment satisfying all the clauses. A single target can encode many simultaneous parity conditions. Some exceptional targets are satisfiable. Missing the list is never used as an UNSAT certificate.

This is a written theorem with two structural steps checked in Lean. The proof has not been independently refereed. The [shared-control construction](#6-sharing-controls-across-many-blocks) uses the exceptional lists to find simultaneous witnesses even when overall rank deficiency is unbounded. The method does not decide arbitrary SAT in polynomial time.

[Compiler](target_cover.py) · [Coupled solver](shared_targets.py) · [Lean](TargetCover.lean) · [Replay](check_target_cover.py) · [Test record](target-cover-experiments.json) · [Audit](../verification.json)

## 1. The problem and the guarantee

**Follow-up.** [Computing successive quotient layers](WIDE-TARGETS.md) removes the cubic test for wider groups under the same independence hypothesis. Its cost is polynomial in the input size plus the sum of the local alphabet sizes. It classifies all exceptions for unit normals. [Cycle elimination](CYCLE-ELIMINATION.md) gives a different representation for one family with unbounded widths.

Work over $\mathbb F_2$. Group $N$ observations into $m=n+2$ nonempty blocks, $n\ge1$. Observation $j$ is the parity $p_j^T x$ of $n$ private bits. A supplied offset $b\in\mathbb F_2^N$ specifies the forbidden value at each position. A clause passes when **some** observation in its block differs from its forbidden value. For the main bound each block has two observations, so $N=2m$. Their two normals need not be independent.

**Independence hypothesis.** For every choice of $n$ blocks there is a choice of one observation per chosen block giving $n$ independent normals. The choices may be different for each subset. This is testable by $\binom m2$ independent-transversal calls. The condition is stronger than having overall rank $n$. In particular it rules out an overloaded proper subset of at most $n$ blocks.

Let $E=\mathbb F_2^N$, let $P:E\to\mathbb F_2^n$ have columns $p_j$, and let $V_i$ be the coordinate space of block $i$. Put
$$
 K=\ker P,\quad G=E/\operatorname{im} P^T=K^*,\quad d=\dim G=N-n.
$$
Write $D:E\to G$ for the quotient. Changing $b$ by $P^T x_0$ only translates the assignment. Thus $t=Db$ is the true target. The nonzero vectors in the blocks of $b+P^T x$ show the equivalence
$$
  \text{the instance is satisfiable}\quad\Longleftrightarrow\quad
  t\in\sum_{i=1}^m D(V_i\setminus\{0\}).
$$
For two observations per block each $U_i=D(V_i)$ is a plane and the summand is that plane with its origin removed. This is the additive formulation of the exact target problem. It treats all target bits together. In the [signed occurrence reduction](AFFINE-SECTION-SAT.md#3-one-forbidden-group-label-versus-one-required-label) the columns would be unit vectors for the source variables. General signed inputs do not satisfy the hypotheses here.

**Theorem.** Under the hypothesis with two observations per block, `TargetCover` does all of the following deterministically in polynomial bit complexity.

1. Compile $\binom d2-m$ choices of one actual observation per block.
2. Compute the **exact** targets missed by all those choices, at most $1+d+m=2m+3$.
3. Given any offset outside those target classes, find $x$ satisfying the original clauses by solving one consistent selected system. Check it on the supplied offset.

For an individual query `recover(b)` returns a checked assignment or `None`. The latter means only that the selected systems missed. A true hole in the punctured sum is necessarily listed. The converse is false. The first part of the proof works for unrestricted block sizes with the same independence hypothesis. For larger blocks the cubic method in this note uses an explicit rank test. See the follow-up above when this test fails.

## 2. One selected system is a quadratic test on the target

Choose one coordinate $j_i$ per block and insist on $p_{j_i}^T x=1+b_{j_i}$ for every $i$. If the selected normals have rank $n$, the dependency space on the selected coordinates is a plane inside $K$. Take a binary basis $u,v$, extended by zeros to $E$. The exact consistency indicator is
$$
 p(t)=(1+u^T\mathbf 1+u^T b)(1+v^T\mathbf 1+v^T b).
$$
Here $u^Tb$ and $v^Tb$ only depend on $t$. Modulo the Boolean relations $t_j^2=t_j$, its squarefree quadratic coefficients form the bivector $u\wedge v\in\bigwedge^2 K$. This leading part is independent of the dependency basis. A selected system of smaller rank will not be needed.

Let $L_2=\sum_i\bigwedge^2 U_i\subseteq\bigwedge^2 G$. Every leading bivector annihilates $L_2$, because the selected coordinates use only one position in each block.

**Spanning lemma.** The span of the leading bivectors of rank-$n$ choices is exactly $L_2^\perp$. A basis of actual choices can be found in polynomial time. This is the construction that avoids iterating over $2^m$ choices.

## 3. Proof of the spanning lemma

We give details of the algorithm because knowing the dimension alone would not supply a deterministic compiler.

### 3.1 A separating functional

Maintain independent leading bivectors obtained so far. If their span is smaller than $L_2^\perp$, elimination gives a functional $H\in\bigwedge^2G$ annihilating the current span and outside $L_2$. Extend this alternating bilinear form on $K$ to $E$. The same letter denotes that extension. It suffices to produce a coordinate choice on which the functional is nonzero.

Let $\Omega$ be the pullback through $P$ of the determinant on $n$ columns. On an ordered tuple of $m$ vectors use the alternating form
$$
                        F=\Omega\wedge H.
$$
Equivalently, sum $H(v_i,v_j)$ times the determinant of the $n$ remaining projected columns over all pairs. Signs are immaterial in characteristic two. Elimination evaluates it by reducing the projected columns and applying $H$ to the two residual kernel vectors, with the pivot product. If the projected rank is below $n$ the value is zero. On a binary coordinate choice of rank $n$ the value is precisely $H(u,v)$.

A tuple with one vector per block will be called a transversal. For any $m+1$ vectors we have the relation
$$
             \sum_j P v_j\, F(v_1,\ldots,\widehat v_j,\ldots,v_{m+1})=0. \tag{1}
$$
Indeed wedging $F$ with any row of $P$ gives zero since that row already occurs in $\Omega$. This relation holds over every characteristic-two extension used below.

### 3.2 Simultaneous reference vectors

Work temporarily over a binary extension of cardinality $q>m^3+2m$. Obtain $r_i\in V_i$ such that every $n$ projected reference vectors are independent. Start with one arbitrary coordinate per block. Visit every $n$-subset. If its determinant vanishes, take independent representatives for it and fill the other positions arbitrarily. Interpolate the current tuple towards this new one on an affine line. The new determinant is nonzero at the far end and all previously required determinants are nonzero at the starting point. Their product is a nonzero polynomial of degree at most $n\binom m2$. Try field elements until all are nonzero together. This preserves every earlier success.

Calibrate $H$ by adding an alternating form internal to each $V_i$. These additions do not change $F$ on any transversal. Fix $n$ reference vectors from blocks other than $i$. Make $F$ vanish on every pair of coordinate vectors in block $i$ followed by these fixed references. The coefficient of the relevant entry of the local form is the nonzero reference determinant. No other local entry contributes, because the pair is the only repetition. Thus independent scalar corrections suffice.

After calibration the restriction of $H$ to $K$ remains nonzero, since its original restriction was outside $L_2$ and we added only elements of $L_2$ after restriction. Nonmembership survives scalar extension by linear elimination. Choose $n$ pivot coordinates of $P$. Appending pairs of the remaining coordinates produces residual pairs from a basis of $K$. Some such tuple has $F\ne0$. It may repeat blocks.

### 3.3 Removing repetitions

The defect of an $m$-tuple is $m$ minus its number of distinct block indices. Keep a nonzero evaluation while decreasing this defect. All entries stay in their respective block spaces. We call a block occurring exactly once a singleton.

**Defect at least two.** There are at most $n-2$ singletons if at least two different blocks repeat, and at most $n-1$ if just one block occurs at least three times. Append the reference vector of a missing block. We want its projection and the singleton projections to be independent. Interpolate the singleton entries from their references to their current values with a single parameter. A suitable independence minor is nonzero at zero and the old $m$-tuple evaluation is nonzero at one. Their product has degree at most $2n+1$, so a suitable simultaneous specialization exists. Now use (1). If deleting any entry of a repeated block always gave zero, the remaining relation would be on independent columns with a nonzero coefficient at the appended column. Thus some deletion from a repeated block retains a nonzero evaluation and lowers the defect.

**Defect one.** Only block $i$ repeats, as a pair. Keep that pair fixed. The other $n+1$ available blocks consist of the $n$ singletons and one missing block. Use the reference at the missing block. For any such roster let $f_j$ denote the evaluation with the $j$th of these $n+1$ blocks omitted. If deletion of either member of the repeated pair gives a nonzero value, we already have a transversal. Otherwise (1) gives
$$
                        \sum_j P v_j f_j=0 .
$$
Whenever every $n$ of these $n+1$ projections are independent, the vector of coefficients $f$ is either all zero or nowhere zero. This follows by deleting a zero coefficient.

On the reference roster at least one $f_j$ vanishes by calibration and bilinearity in the repeated pair. On the desired roster the coefficient omitting the originally missing block is nonzero. We connect them by changing one singleton at a time. First interpolate all $n$ destination singletons towards the references with a shared parameter, taking zero to mean all references and one the original values. Require the terminal evaluation to remain nonzero and **each intermediate roster** of the one-at-a-time path to have every $n$ projections independent. At zero all those minors are nonzero. The terminal evaluation is nonzero at one. The product degree is at most $n(n+1)^2+n<q$. A deterministic scan suffices.

Across a one-entry change the coefficient omitting that entry is unchanged. Hence the all-zero and nowhere-zero states cannot switch directly. Some roster has both a zero and a nonzero coefficient. At that roster (1) forces a nonzero deletion of a repeated member, as desired. This argument also covers the case where the starting or final roster is already mixed.

**Return to binary coordinates.** On the resulting transversal, replace each vector in turn by an actual coordinate of its block preserving nonvanishing. Multilinearity guarantees such a coordinate. The local calibration terms vanish there. Thus the original binary $H$ detects a new leading bivector. Repeating at most $\binom d2$ times proves the spanning lemma constructively.

## 4. Why every cubic term reduces for planes

This is the step giving a **linear** exception bound. Suppose every block has two entries. Then $N=2m$ and $d=m+2$. For any $s\ge1$ blocks, their projected spaces satisfy
$$
                 \dim \sum_{i\in S} U_i \ \ge\ s+\min(s,2). \tag{2}
$$
Indeed their preimage coordinate space has dimension $2s$. Its intersection with $\operatorname{im} P^T$ has dimension $n-\operatorname{rank} P_{\bar S}$, with $P_{\bar S}$ formed from the unselected blocks. The complementary rank is at least $\min(n,m-s)$ by the transversal hypothesis, using a subset or extending to an $n$-subset. This proves (2), including dimension two for singletons.

Write $U_i=\langle a_i,b_i\rangle$, $w_i=a_i\wedge b_i$. The $m$ local bivectors are independent. In fact, a nonempty binary sum over $s$ planes has matrix $AJA^T$, where the columns of $A$ are the plane bases and $J$ is the invertible block exchange matrix. If zero, the row space of $A$ is totally isotropic for a nondegenerate form on $2s$ coordinates, so has dimension at most $s$, contrary to (2). This proves the selection count.

**Contraction lemma.** Under (2), if a trivector $T\in\bigwedge^3 G$ has every contraction by a covector in $L_2$, then $T=0$.

**Proof.** Extend scalars to an infinite field of characteristic two for this proof only. Write $\iota_x T=\sum_i c_i(x)w_i$ with linear coefficients, using independence. For all $x,y\in G^*$ we have
$$
            \sum_i c_i(x)\big(x(a_i)y(b_i)-x(b_i)y(a_i)\big)=0 \tag{3}
$$
by alternatingness. Fix the index whose coefficient is to be shown zero. Remove some other plane $U_j$ by passing to $G/\langle u\rangle$ with a generic $u\in U_j$. On the dual side this restricts both arguments to $u^\perp$ and the $j$th term vanishes.

To justify genericity, a subset $S$ of remaining planes can lose at most one dimension. If it is tight in (2), $U_j$ cannot be in its span, by applying (2) to $S\cup\{j\}$. Thus finitely many proper subspaces of the plane are forbidden. Choose **two linearly independent** such $u$ outside their union. Both quotients retain (2) for all remaining planes. Their dual hyperplanes sum to the entire old dual. Repeat for each other plane. At the last plane there are $p,q$ in the remaining dual taking values $(1,0),(0,1)$ on its basis. Equation (3) forces $c_i(p)=0$. Testing $x$ and $x+p$ against $q$ then gives $c_i(x)=0$ for every $x$. Linearity propagates vanishing from both children to the parent. All coefficients vanish, and hence all contractions of $T$ vanish. No generic choices are needed in the executable algorithm.

Now work in the Boolean ring on $d$ target coordinates. The highest squarefree part of multiplication of a quadratic by a coordinate is exterior multiplication, because repeated coordinates drop in degree. If the cubic parts of all $t_jp(t)$ for the compiled indicators failed to span the cubic layer, a nonzero trivector dual to that layer would annihilate them all. Each of its contractions would annihilate $L_2^\perp$ by Section 3 and hence belong to $L_2$, contradicting the lemma. Thus every cubic reduces to degree at most two modulo the vanishing equations for missed targets.

## 5. Computing the missed targets without a target scan

Represent a possible missed target by the values of all squarefree monomials through degree three, including one. Form a linear space $W$ of candidate value vectors by imposing the equations $p=0$ and $t_jp=0$ for all compiled indicators and coordinates. This relaxation need not consist of true evaluations. The previous section implies that restriction to degrees at most two is injective on $W$. The compiler also checks this rank condition directly. Since the $\binom d2-m$ indicators have independent leading parts,
$$
               \dim W \le 1+d+\binom d2-\left(\binom d2-m\right)=1+d+m.
$$

At a prefix, split its current subspace for coordinate $j$ by imposing, for $b=0,1$,
$$
                       y_{S\cup\{j\}}=b\,y_S\qquad (|S|\le2).
$$
The two child spaces have trivial intersection by injectivity on the low degrees. Their dimensions therefore sum to at most the parent dimension. Discard zero spaces. At all depths combined the routine sees at most $1+2d\dim W$ attempted children and the root. Every missed target follows its actual evaluation vector down this tree. Conversely after all splits a nonzero vector has every coordinate equal to the constant coordinate times the indicated Boolean monomial. Its constant must be one, so the resulting target really is missed. This proves the claim and gives a direct enumeration algorithm. Equivalently, the evaluation vectors for distinct targets are independent by separation under the coordinate multiplications.

For arbitrary block widths the rank test is a sufficient condition for the same traversal with bound $1+d+\dim L_2$. If it fails, `exceptions is None`. The selected systems remain sound. An empty exception list means that every target is covered, a different outcome.

## 6. Sharing controls across many blocks

Let block $i$ have private variables $x_i$ and offset $b_i+C_i y$ with shared binary controls $y$ lying in a nonempty supplied affine space $Y$. The private variables are disjoint. Inside $Y$, let $r_i$ be the rank of the induced target map $D_i C_i$ on its direction space. If the exception list is $E_i$, each exception pulls back to an empty set or an affine subset of relative mass $2^{-r_i}$.

**Simultaneous recovery theorem.** If $\sum_i |E_i|2^{-r_i}<1$, then for **every** tuple of base offsets the system has a simultaneous model and `couple` finds one in deterministic polynomial time. There is no bound on the number of blocks sharing the controls. They need not be independent events.

Compute the preimage flats of the actual exceptions. On any subspace cut by additional control bits, use its size minus the sum of its intersections with those flats. This lower bound is additive under further splitting. A strictly positive bound can be preserved at every step. The code also tries a fixed forest of pair corrections when the initial sum is too large, as in [Hunter's bound](https://doi.org/10.1017/S0021900200104164). At each point the induced forest on the violated events has at most the number of those events minus one edges if any event occurs. Adding the pair counts thus preserves the lower bound on every slice. Failure of this sufficient test is inconclusive. At a recovered control word each private solve has a guaranteed hit. The code checks every original observation block.

**Growing family.** Take $n\ge3$. One private template consists of $n-1$ adjacent pairs $(e_i,e_{i+1})$, two more copies, one each of the first and last pairs, and the pair $(\mathbf1,e_1)$. To see the transversal condition, initially view the two extra endpoint copies as singleton choices $e_1,e_n$. The resulting $n+1$ groups form the path of adjacent pairs with one singleton at either end. After omitting one group, choose towards the left on the left segment and towards the right on the right segment, covering all $n$ coordinates. Any $n-1$ of the path groups therefore match distinct units, and the all-ones column is independent of those units. Adding the second endpoint options preserves the property.

Use $n^2$ copies with arbitrary offsets and independently chosen invertible target changes of the same $n+4$ controls. These changes lift through the quotient by elimination. Even the uniform mass bound $n^2(2n+7)/2^{n+4}$ is below one for all sufficiently large $n$. There are $n^2(n+2)$ clauses on $n^3+n+4$ bits. The rank deficiency of the whole family is at least $2n^2-n-4$, and every block sees every control direction. Neither enumerating all controls nor paying exponentially for the overall deficiency is necessary for this family. This is a sufficient family of **positive instances**. It does not give a two-sided classification of high-deficiency formulas.

The replay at $n=7$ has 49 blocks, 354 bits and 441 clauses. The offsets make control zero miss every compiled list. The actual exception bound used is $735/2048$. Control mask 1024 succeeds. The family includes simple path structure. The theorem itself accepts any template passing the transversal test.

## 7. What still fails

In bit-mask notation take the five pairs of normals
$$
 (2,7),\quad(2,3),\quad(6,2),\quad(7,1),\quad(1,6)
$$
on three private bits with forbidden offset 217, read in order from the least significant bit. The compiler's target is 121. The unique model is 2. Its closest compiled selection requires changing two chosen observations. Trying every single change still misses. The [replay](check_target_cover.py) checks uniqueness by enumeration and verifies failure of the corresponding zero-control coupling. The hit list is thus insufficient as an exact solver on the prescribed exceptions.

The immediate question is whether a deterministic procedure can classify those remaining targets *together* using the actual observation vectors, without a search exponential in $n$. Reducing the number of queries to a linear list does not bound the cost of answering any one of them. Even completing this step would leave general block sizes, deficient subfamilies and uncontrolled coupling to handle.

## 8. Cost and evidence

Let $L$ be the explicit bit length, including dimensions, matrices, offsets and any supplied control changes. All base dimensions are at most $M=L+2$. A deliberately loose upper bound for the compiler, checks, exception enumeration when the cubic condition passes, the simultaneous control search and recovery is $O(M^{50})$ bit operations and polynomial space. This is a bound for the stated procedures, including their inconclusive returns. The following ledger gives slack for elementary bit operations and indexing.

* Reference construction tries $O(M^2)$ subsets with ordinary augmenting paths for independent representatives. An augmentation scans $O(M)$ groups, using binary elimination and exchanges on $O(M)$ coordinates. At most $M$ augmentations suffice per subset. The extension field has size $O(M^3)$ and degree $O(\log M)$. Trial division over binary polynomials to find an irreducible modulus as implemented costs at most $O(M^6)$ polynomial divisions on $O(\log M)$ bits. Inversion by powering and schoolbook operations cost at most $O(M^3)$ bit work per field operation.
* At most $O(M^2)$ separation rounds are needed. Each has $O(M)$ defect steps trying at most $O(M^3)$ field points, each checking at most $O(M^2)$ minors or evaluations. Each uses $O(M^4)$ field operations including formation of projected entries. Initial calibration, coordinate specialization, reference interpolation and dual-space elimination fit within $O(M^{15})$ scalar operations overall. The cache need store only polynomially many length-$N$ field vectors. At most $O(M^8)$ distinct interpolated vectors can be created, counting failed attempts.
* The cubic matrix has $O(M^3)$ rows and columns. At most $O(M^3)$ children need be attempted even using the wider quadratic bound. Each split takes polynomial elimination on at most $O(M^3)$ coordinates. The same $O(M^{15})$ scalar allowance suffices. At most $O(M^3)$ preimage flats over all blocks, $O(M^6)$ initial pair counts and $O(M)$ control-bit rounds suffice. Counts and their sums use $O(M+\log M)$ bits. Gaussian ranks and exact powers of two give every count. The program needs no storage proportional to the number of target values. Allowing even $O(M^{15})$ bits of working storage and a full linear scan for each scalar access is within the stated bound. As usual the degree-three traversal bound refers to `degree=2` in the implementation.
* Independent replays use exhaustive routines outside this cost bound. On 148 small templates the tests accepted 122 and rejected 26 on the rank premise. They compared every target of the accepted templates with direct assignment enumeration and explicit punctured sums, and checked the leading rank against all coordinate transversals. They recovered 13,890 targets. Among the misses, 371 were satisfiable and 715 had no model. Six wider templates lacked cubic closure. The separate rank-based enumeration test also closed on 127 of 160 general quadratic systems. [Recorded outputs](target-cover-experiments.json)

**Formal scope.** [TargetCover.lean](TargetCover.lean) proves `contraction_zero` for an arbitrary separation tree with the stated linear hypotheses and `distinct_states` for nonzero vectors carrying separate coordinate eigenvalues. Constructing the tree by generic quotients, the separation algorithm, exterior-algebra identities, bit costs and the solver correspondence are written arguments. The public theorem audit and the computational replays are separate checks.

**Related work and attribution.** This is AI-assisted work for intersection-certificates. [OpenAI Codex and Yichuan Wang](https://airaxiv.com/papers/pdf/2611.0031/?t=1795383815&v=1) give a randomized algorithm for arbitrary affine clauses parameterized by maximum rank deficiency. It covers fixed prescribed targets under its randomized guarantee. [Brouwer's binary covering inequality](https://ir.cwi.nl/pub/2507/2507D.pdf) bounds the dimension of an irredundant cover and motivated thinking about the spaces of missed targets. The earlier [projection obstruction](AFFINE-SECTION-SAT.md#4-an-obstruction-to-low-dimensional-discrepancy-tests) concerns rank-limited queries. The present test uses the full changed observations. We offer the constructive leading-span lemma and linear exception bound for review. No historical priority or unrestricted polynomial SAT claim is made.
