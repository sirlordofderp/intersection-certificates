# When every binary grouping is expensive but the equations are easy

**Result.** There are systems of $M=4^s$ constraints, each testing three binary parities, for which *every* binary tree of exact projections needs some intermediate ternary Walsh row with at least $2^{\sqrt M/2}$ terms. This holds even if the solver can use multiple rows and can choose which side of the projected relation to detect. Yet a deterministic algorithm on the **same input** recognizes the equations, counts solutions and recovers an original witness, or proves there is none, in polynomial bit complexity. The separation is superpolynomial in explicit input length. It is a lower bound for a specified representation of intermediate relations.

The construction can also carry an arbitrary quadratic system. Processing its coding layers is polynomial. Processing the system left inside is the unresolved issue. In particular the construction does **not** decide arbitrary SAT in polynomial time.

[Projection](walsh_join.py) · [Recognition, contraction and recovery](quadratic_core.py) · [Constructed family](coded_products.py) · [Lean](CollectiveJoin.lean) · [Tests](check_collective_join.py) · [Results](collective-join-experiments.json)

## 1. Keeping more than one row

Use bits in $X=\mathbb F_2^n$ and characters $\chi_a(x)=(-1)^{a\cdot x}$ valued in $\mathbb F_3$. A row is a sparse linear combination of characters. A factor accepts when **any** of its rows is nonzero. The instance requires every factor to accept. A signed clause needs just one two-term row per literal, $1-\chi_i$ for a positive literal and $1+\chi_i$ for a negative one. This includes empty clauses and arbitrary widths.

**Joint projection theorem.** Start with the constant-one row. At each cut in a given order, let $O$ be the binary span of within-row support differences of the unprocessed factors. Multiply each current row by each row of the next factor. In each product separately collect terms with equal masks, discard zeros, then group by cosets modulo $O$. Translate each group's masks by any one of its masks. Replace the resulting list by a basis of its ternary coefficient rows. The new disjunction accepts $x$ exactly when the processed constraints have a simultaneous solution in $x+O^\perp$.

For the proof, two disjunctions hold at a common point exactly when at least one pair product is nonzero there. For a single product the [fibre theorem](FIBRE-PROJECTION.md) gives the claimed extension criterion by character independence on $O^\perp$. Each group translation multiplies a row by a sign. Taking the row span preserves the common zeros because evaluation is linear. A singleton row can be replaced by the constant one and the entire disjunction then accepts everywhere. An empty list rejects everywhere.

For induction, the previous exterior span includes both the next factor's directions and the new exterior. A previously projected solution can therefore be lifted without changing the next factor's truth or the new exterior observations. Conversely every full prefix solution witnesses both inputs to the join. At the end the exterior is zero. Reverse the records, choosing a product whose coefficients on the current fibre do not all vanish, then fix free bits while keeping that restriction nonzero. Back substitution preserves the exterior. Each step supplies a point satisfying both the new factor and the preceding message. The implementation checks the final assignment against every original factor.

**Sufficient width bound.** Let $P$ be the analogous span of differences of all processed rows in the original input. Every normalized group uses masks in $P\cap O$. Indeed, before normalization all differences in a pair product belong to $P$ by induction, and two masks in a group differ by an element of $O$. Row operations introduce no new masks. For $\lambda=\max_{\rm cuts}\dim(P\cap O)$, a dictionary of $2^\lambda$ masks suffices for this order, including temporarily retained groups. The program caps the dictionary directly. It need not compute an optimal order. Exceeding the cap gives `OUTSIDE`.

In the cyclic not-all-equal example from the earlier checkpoint, take triples in cyclic order. Between triples, at most four original coordinates occur on both sides of a cut. Each side's span is supported on its own coordinates. Thus a budget of 16 suffices for the one-row triple encoding, including after an invertible binary coordinate change. The same proof with the two clauses of each triple kept adjacent gives at most five shared coordinates inside a pair. Appending pins on the first three variables still uses at most seven shared coordinates, by inspection of the two ends of the prefix. The old 24-bit exit at budget 128 is retained as a regression alongside the new successful lift. This cycle is also amenable to ordinary bounded-width dynamic programming.

### A separation from a single positive test

Take $r$ exterior bits $x_i$, and private bits $p_{i0},p_{i1},q_{i0},q_{i1}$. Put
$$
 A=\sum_i(1-\chi_{x_i})(\chi_{p_{i0}}+\chi_{p_{i1}}),\quad
 B=\sum_i(1-\chi_{x_i})(\chi_{q_{i0}}+\chi_{q_{i1}}).
$$
Here subscripts denote coordinate masks. Require both $A+B$ and $A-B$ nonzero. Their supports agree, so neither has a private direction relative to the other. Project the pair while preserving $x$. Exactly $x\ne0$ extends. For an active $i$ give its two $p$ bits equal signs and give every other pair opposite signs. At $x=0$ both sums vanish for every private assignment.

The first projected row has at most $8r$ terms. In $A^2-B^2$ the private-mask-zero contributions cancel. Each remaining group is a nonzero multiple of $(1-\chi_{x_i})(1-\chi_{x_j})$, allowing $i=j$. This uses only masks of weight at most two, and diagonal groups give the individual tests since $(1-\chi)^2=2(1-\chi)$. For the coordinate order in the implementation these groups have distinct leading masks for distinct unordered index sets, with repetitions proportional. Suffix pins leave the same types after specializing the pinned bit, or produce zero or a constant. Thus $8r+(r+1)^2$ dictionary entries suffice even with a suffix pinning every $x_i$.

In contrast, any single ternary row $h$ nonzero exactly off zero has $h^2=1-\mathbf1_{\{0\}}$. The point indicator has every Fourier coefficient equal to $2^{-r}$ in the field. Hence $|\operatorname{supp}\widehat h|^2\ge 2^r-1$. This comparison fixes positive polarity. A complement test is easy here. The next result handles **both** polarities.

## 2. A lower bound for either polarity

**Level lemma.** On $2t$ bits let $q(u,v)=u\cdot v$. Any nonzero ternary function $f$ supported on either level of $q$ has at least $2^t$ nonzero Walsh coefficients.

Write $p=(-1)^q$, so $pf=\sigma f$ for a fixed sign. Let $S$ be the Fourier support of $f$, $b=|S|$, and $J$ exchange the two halves of a bit vector. The functions $g_d(x)=p(x)f(x+d)$ belong to the span of the $b$ functions $p\chi_a$ for $a\in S$. But
$$
 g_d(x)=\sigma p(d)\chi_{Jd}(x) f(x+d),
$$
by the polar identity. Thus each has support exactly $S+Jd$ in frequency space. The union is the full frequency space. A basis selected from this family has at most $b$ members and must see every frequency since coordinate extraction is linear. Therefore $2^{2t}\le b^2$. Character coordinates exist over the ternary field by ordinary orthogonality, since the size of the cube is invertible. The argument also works over other fields of odd characteristic.

More generally, restricting a quadratic of polar rank $2t$ to a nondegenerate $2t$-dimensional slice through a nonzero value of $f$ gives the same bound. Affine substitution only maps each character to a signed character and may merge terms. The proof uses the invertible polar map, independent of the affine part after normalizing the sign at zero.

**Message model.** A full binary tree has precisely the given factors as its leaves, once each. For the leaf set below a node, the exterior observes the parities used by all other leaves. A message must answer, on every attainable tuple of those observations, whether there is a simultaneous extension satisfying the selected leaves. The exterior *equations* are not yet required. The observations can equivalently be supplied in any binary linear basis. A node may represent either this predicate or its complement by the disjunction of nonzero tests of arbitrary ternary Walsh rows. This includes accepting when all rows vanish. It may choose its own polarity. We do not charge for finding the best tree.

This is the exact relation computed in Section 1 for a chain of prefix joins. It excludes changing the original equations across the cut, general circuits combining the tests, and answering only selected exterior queries. It does not constrain all SAT algorithms.

## 3. A family that defeats every such tree

Start with an explicit quadratic $F:\mathbb F_2^n\to\mathbb F_2^m$, $m\ge1$, and target $y$. In each coordinate express $F_j(w)+y_j$ as a sum of products of affine bits $p_I(w)q_I(w)$. For instance, use each monomial separately with a constant-one factor when needed. Choose $s\ge2$ so there are enough distinct $s$-subsets $I$ of $[2s]$ in each coordinate. Use $M=2^{2s}$ locations per coordinate, indexed by $a\in\mathbb F_2^{2s}$. Write $a^I=\prod_{i\in I}a_i$. Each coordinate has its own bank given by
$$
 g_a=L(a)+\sum_I p_I(w)a^I,\qquad
 h_a=R(a)+\sum_I q_I(w)a^{I^c}.
$$
$L,R$ have degree at most $s-1$ in the location bits. Their coefficients are independent private variables, $D=\sum_{k<s}\binom{2s}k$ per polynomial. For a fixed location, $g_a,h_a$ are affine in the actual unknowns. Give each bank $M-1$ further independent bits and use them as the first shares $z_a$, with the last share equal to their sum. Each leaf imposes just
$$z_a=g_a h_a.$$
Its ternary feasibility indicator is a sum on at most eight characters. The differences of its actual support span the three observable linear masks. Indeed the masks are independent by the private constants and share, and the graph of $z=gh$ has no nonzero translation symmetry. A displacement $(c,d,e)$ preserving the graph would require $e=ch+dg+cd$ identically. The indicator has a nonzero constant Fourier coefficient (half the points), so its support span and difference span agree.

**Decoding and size.** The sum over locations of a squarefree monomial is one modulo two exactly for the full set of variables. Products involving either noise polynomial have degree below $2s$. The middle terms give the full set precisely when the two paired indices agree. Consequently
$$\sum_a g_a h_a=F_j(w)+y_j.$$
This is exactly the consistency test for the shares. Each source solution has $2^{2mD}$ extensions, since both noise polynomials are arbitrary and then the shares are determined. Conversely the low $n$ bits of every solution solve the source. The capacity $\binom{2s}s\ge 2^s$ follows by choosing one of each of $s$ disjoint pairs. Taking $s=\max(2,\lceil\log_2(1+T)\rceil)$ for maximum summand count $T$ gives polynomial size and construction time. Increasing $s$ deliberately defines the asymptotic separation family. Complexity charges all $M$ locations, never just the bit length of $s$.

### Proof of the tree bound

We use two elementary binary Reed–Muller facts.

* A nonzero degree-at-most-$d$ multilinear polynomial in $b$ bits is nonzero at at least $2^{b-d}$ points for $0\le d\le b$. Induct by writing $u+x_b v$. If $v$ is nonzero, at least one bit choice works wherever $v$ is nonzero. Otherwise double the count for $u$ (the bound for $d=b$ is immediate).
* Values of degree-at-most-$(s-1)$ polynomials on any fewer than $2^s$ locations are freely prescribable. The orthogonal complement of their evaluation code is the degree-at-most-$s$ code. Inclusion follows by summing monomials as above and equality by binomial symmetry and independence of multilinear monomials. A failed prescription would give a nonzero dual word supported on those locations, contradicting the first fact.

Set $K=2^{s-1}$. Choose a deepest node including at least $K$ leaves of some one bank. Both children include fewer than $K$ from each bank. Thus the selected subsets $S_j$ have sizes below $2^s$, with some $t=|S_j|\ge K$. All exterior observations of $g,h$ determine their selected values uniquely by the first fact. This holds for any simultaneous changes to $w$ and the noise variables. Within each touched bank all unobserved shares are free subject only to their sum. Therefore exact feasibility is equivalent to the simultaneous equalities
$$\sum_{a\in S_j}g_a h_a=\sum_{a\notin S_j}z_a.$$
Untouched banks impose no new test.

Fix $w$, set all shares to zero, and fix the other banks' selected $g,h$ to zero using the second fact. Vary the $t$ selected $g$ values and the $t$ selected $h$ values in the distinguished bank independently. Gaussian elimination gives affine sections for those prescriptions, so the resulting exterior inputs are affine functions of these $2t$ bits. The exact message restricted to these inputs is $u\cdot v=0$. Both levels occur. In whichever polarity the node uses, at least one row is nonzero somewhere and each row is supported on the appropriate level. The level lemma forces at least $2^t\ge2^{\sqrt M/2}$ terms in some row, even before restriction.

Already the single bank for $w_1 w_2=1$ has explicit length polynomial in $M$ and this bound grows faster than every polynomial in that length. The argument also allows many banks with shared source variables. It survives arbitrary invertible affine input reparametrization. Mixing **output equations** before constructing a tree is a different algorithm and is central to the escape below.

## 4. A polynomial way through the same family

### Recovering the equations without a supplied code

For a scalar ternary row $f$ define the binary failure bit $Q=\mathbf1_{\{f=0\}}$. In the ternary field $1+f^2=-(-1)^Q$. Compute its sparse expansion by convolution. Interpolate a binary quadratic candidate $q$ for $Q$ from the origin, unit vectors and pairs. For each coordinate $i$ write $q(x+e_i)+q(x)=b_i+r_i\cdot x$. Test by coefficient comparison that
$$ (1+f^2)(x+e_i)=(-1)^{b_i}\chi_{r_i}(x)(1+f^2)(x). $$
The left side changes coefficient signs, the right side translates masks and applies one sign. Checking all occupied masks suffices since translation is bijective. If these identities hold, the sign agrees up to the fixed minus sign at the origin and hence throughout the cube by single-bit flips. If $Q$ is quadratic, interpolation is exact and the checks pass. This recognizes the entire scalar quadratic subclass without evaluating a truth table. On the constructed bank indicators $Q=z+gh$.

### Eliminating all constant derivatives

Translate the target to zero. Form the common polar radical
$$R=\{r:F(x+r)+F(x)=F(r)+F(0)\ \text{for all }x\}.$$
Compute it by stacking the binary polar matrices. $D(r)=F(r)+F(0)$ is linear on $R$ by the displayed identity. Restrict the input to a linear complement of $R$, and quotient the output by $D(R)$ using a basis of its annihilator. A complement point $x$ solves this smaller system precisely when $D(r)=F(x)$ is solvable. Echelon elimination retaining the input labels supplies a correction. Each surviving point has exactly $2^{\dim R-\dim D(R)}$ lifts.

When $R=0$, find all output combinations annihilating every quadratic coefficient. Their affine equations are necessary. If inconsistent, reject. Otherwise parametrize their full solution flat, retain a complement of the affine combinations in the output dual and substitute. This is a bijection on solutions. Recompute both tests after each change. Every successful operation decreases the sum of dimensions. A recorded lift and a running sum of the free exponents suffice.

For the coded family, all even share changes are in the first derivative image. In fact the derivative image is exactly their direct sum. In every row a radical direction has $g,h$ increments zero because $g,h$ have independent linear parts and the polar is $\Delta g\, h_{\rm lin}+\Delta h\,g_{\rm lin}$. Thus only the share increment remains. The first quotient retains just the bank sums, up to a change of coordinates. The remaining noise can now be removed since it does not affect these sums. The construction does not require the solver to know the banks. Invertible affine changes of inputs and invertible output combinations with corresponding target translation preserve this argument for the quadratic entry point.

**Terminal rule.** With initial dimensions $n_0,m_0$, put $U=n_0+m_0+2$. If the remaining input dimension $k$ or output dimension $h$ is at most $\lfloor\log_2 U\rfloor$, count and recover exactly. Enumerate inputs when $k\le h$. Otherwise count by the $2^h$ quadratic character sums from [the decoder study](COMPUTATIONAL-ROUTES.md), and successively pin bits while preserving positive count. To evaluate a phase, write a coupled pair as $xy+xA+yB+C$. Summing its sign over $x,y$ gives $2(-1)^{AB+C}$, still quadratic in the other bits. An affine phase sums directly. Multiply the core count by the recorded power of two and lift any successful word. The code checks the original target.

This proves polynomial decision, **exact counting** and recovery for the advertised single bank and more generally whenever the final dimensions meet the test, including when the source output count is at most $\lfloor\log_2 U\rfloor$. Arbitrarily many input equations may disappear. If neither dimension is small, this rule gives `OUTSIDE`. Counts reported by `solve_core` refer to its own input, including when it was called on a residual.

## 5. Bit costs and what remains

For sparse joins assume explicit compact coordinates. With $N=L+2$ on the signed profile path, mask lengths, factor counts and rows per input factor are $O(N)$, individual input row lengths and the dictionary cap $B$ are $O(N^2)$, including the earlier scalar replacements. The signed literal path has a smaller linear cap with minimum 128. Each message has at most $B$ rows of length at most $B$. A step has $O(N^3)$ pair products of at most $O(N^4)$ raw terms each. Even a linear scan on every insertion costs $O(N^9)$ bits per product. Each of $O(N^7)$ terms per step can trigger a group reduction with at most $B$ pivots, at most $B$ coefficient updates each and $O(N^3)$ bit cost per dictionary lookup. Over $O(N)$ steps this fits $O(N^{16})$ bit operations with room for sorting, suffix echelon tables, storing the products and reverse lift by bit restrictions. For a direct sparse call replace $N$ by two plus the explicit size and numerical budget. No parameter is silently bounded in the width theorem.

Recognition at the signed cap uses at most $O(N^4)$ terms per squared row. Quadratic interpolation takes $O(N^2)$ samples. Comparing masks even by linear search for every coordinate and row fits $O(N^{12})$ bit operations. For the core procedure each of at most $U$ steps uses arrays of at most $O(U^2)$ coefficient words of $O(U)$ bits, at most $O(U^2)$ polar equations, and at most $O(U^2)$ interpolation evaluations by direct substitution. Polynomial scans, binary row reduction and storing all lifts fit $O(U^{12})$. Each terminal count uses at most $U$ phases, each with at most $U$ pair eliminations, each multiplying two affine forms with $O(U^2)$ pairs of terms and toggling them even by linear scans of $O(U^2)$ words. There are at most $U+1$ counts. Signed integer intermediates have $O(U)$ bits by the phase expansion and lift multiplicities. This also fits $O(U^{12})$. All storage is polynomial. For arbitrary sparse scalar rows the same recognition estimate uses their explicit length including declared input dimension. The called core has dimensions linear in that measure.

The added attempts preserve the [profile ledger](FIBRE-PROJECTION.md) of $O((L+2)^{20})$ bit operations and the separate [signed quadratic ledger](PFAFFIAN-SLICES.md#5-cost-and-verification) of $O((L+2)^{29})$. Both are **three-outcome bounds**. The historical solvers may already decide an instance before the new attempt runs. A cap and refusal never imply unsatisfiability.

**Where the full difficulty can live.** At a nonempty stable core the polar forms are linearly independent and their common radical is zero. Deciding arbitrary such cores is already SAT-hard under polynomial reductions. Compile signed clauses by chaining products of false bits with uniquely determined gate variables, then apply the contraction alone without the small-core cutoff. If this detects contradiction use the fixed stable impossible equations $xy=1,xz=1,yz=0$. For the empty satisfiable core use $xy=1$. The example polars are independent with trivial common radical. Otherwise use the resulting stable core. The lifts above recover an original assignment in the satisfiable case, including from the stored empty core. Conversely checking a core assignment is polynomial. This argument allows general quadratic equations after output mixing. The signed reduction does not bound the final dimensions logarithmically.

The analogous issue appears inside the coded family itself. Any compiled instance can be inserted, with polynomial overhead. The exact coding escape then returns to that underlying problem. Consequently success on the padding cannot establish an unrestricted time bound. Even the elementary cycle $x_ix_{i+1}=1$ gives a stable positive system where this one cutoff refuses, although the equations are easy by other methods.

**Research priority.** Seek a transformation acting directly on a large stable core. For a proposed change of variables, require a checkable lifting equation on the entire remaining target and a bound on the cumulative representation size. A useful test is whether the step still acts after both constant derivatives and affine output combinations are gone. A viable alternative can answer fewer exterior queries than an exact message, but must prove those queries suffice for both outcomes.

## 6. Evidence, attribution and limits

* [Lean source](CollectiveJoin.lean) proves the sparse cover lemma, the level support bound given character duality and the polar identity, the joint projection equivalence given grouped coefficients and equal spans, the translation lift equivalence, the paired sum identity given orthogonality, and propagation of sign agreement along flips. These use the earlier [cube theorem](SwitchedPencil.lean). The code distance and tree argument, realizations of the hypotheses, complexity analysis, SAT reductions and correctness of the complete Python programs are written arguments. The audit does not check those end to end.
* [Replay](check_collective_join.py) compares 400 disjunctive systems with exhaustive search, checks 7,646 fibre contexts, classifies all 6,561 ternary functions on three bits, and compares 600 random quadratic systems with enumeration. Exactly 86 of those systems exceed the core cutoff. The tests also enumerate all nonzero ternary functions supported on either inner-product level for one and two pairs. All 680 subsets of sizes two and three in a 16-location bank and 240 sampled subsets in a 64-location bank pass the interface checks. The 109-input single-bank instance has $2^{44}$ solutions by the counting theorem. Signed examples are decoded and checked. These finite tests do not prove the asymptotic statements.
* Run `python research/check_collective_join.py` for this suite or `python verify.py --report verification.json` at the repository root for the pinned audit and replays.
* This is AI-assisted research in the intersection-certificates project. Relevant precedents include [project-join trees](https://arxiv.org/abs/2008.08748), [Fourier-domain variable elimination](https://proceedings.mlr.press/v48/xue16.html), [finite-field uncertainty principles](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonY_WigdersonA_2021.pdf), [Reed–Muller distance and duality](https://arxiv.org/abs/2002.03317), and [multiplicative sharing from Reed–Muller type codes](https://experts.illinois.edu/en/publications/multiplicative-secret-sharing-schemes-from-reed-muller-type-codes/). The contribution proposed for review is the specific message separation, coded construction and recognition-and-recovery route. No historical priority is asserted for the component techniques or the combined result.
