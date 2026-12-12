# When signed affine corrections need exponentially many terms

[Implementation](phase_cover.py) · [3-CNF construction](hidden_edges.py) · [Lean](PhaseCover.lean) · [Small checks](check_phase_cover.py) · [Barrier checks](check_phase_barrier.py) · [Audit](../verification.json)

This is an AI-assisted research note for review. It gives a negative answer to the proposed universal progress inequality for algorithms whose retained columns are intersections of the input clause regions. A different representation has short, exactly verifiable certificates on the same family. The conclusions are specific to proof representations. No lower bound for arbitrary SAT solvers is implied.

## 1. Statements

For a signed formula on $q$ bits let $F_i$ denote each clause's falsifying subcube. A column is supported inside **one named** $F_i$. We consider affine indicators $1_A$ for binary affine flats $A\subseteq F_i$ and the more general columns $1_A(-1)^Q$ with $Q$ a binary quadratic. In both models allow arbitrary real coefficients. The stopping test is
$$
 R=\sum_{x\in\{0,1\}^q}\left(1-\sum_j c_j f_j(x)\right)^2 < 1.
$$
This is an unnormalized sum. Every model contributes one. Threshold certificates can therefore prove UNSAT without exactly representing the constant function.

**Theorem A.** There is an unbounded family of unsatisfiable signed 3-CNFs with linearly many variables and clauses in a size parameter $n$, for which the following hold.

* Using intersections of original falsifying subcubes, or even arbitrary coordinate subcubes contained in individual failures, any certificate passing the test needs $2^{\Omega(n)}$ columns. Coefficient sizes, signs, adaptive choice, batch size and order are unrestricted. The proof covers a larger class specified in Section 4.
* For arbitrary affine indicators the total absolute coefficient weight $\sum_j|c_j|$ must be $2^{\Omega(n)}$. This does **not** prove the same term count for arbitrary affine indicators with unbounded weights.
* There is a constructive exact certificate with at most $3652n$ quadratic-phase columns, each with coefficient $\pm1/2$. Its supports are coordinate subcubes. Even the sum of the coefficients' absolute values is linear.

Here $n$ is half the vertex count in the underlying graph. With ordinary binary variable names $L=O(n\log(n+2))$, so the exponential bounds in $n$ are superpolynomial in the explicit input length. The [second note](PHASE-WEIGHT.md) gives an exponential weight obstruction even for arbitrary quadratic phases on a different family and a solver that bypasses both weight and enumeration on that family.

### Consequence for progress by least squares

Start with residual one. After each batch refit the constant by orthogonal projection onto the retained span. Suppose every reached UNSAT state with $R\ge1$ admits relative decrease at least $M^{-a}K^{-\alpha}$ for at most $M^b K^\beta$ new columns, where $M=L+2$, $K$ is one plus the cumulative number added, and $a,b,\alpha,\beta\ge0$ are fixed with $\alpha+\beta<1$. After $t$ rounds before crossing, $1\le R_t\le2^q\exp(-tM^{-a}K_t^{-\alpha})$ and $K_t\le1+tM^b K_t^\beta$. Hence $K_t^{1-\alpha-\beta}\le1+q M^{a+b}$. This bounds $K_t$, then $t$, then the final crossing batch polynomially. The first bullet contradicts this for the coordinate representation. This rules out the proposed guarantee even **on a rule's own trajectory** if it relies on these columns and this stopping test. A solver with a different UNSAT test could exit earlier.

For the positive stopping test set $E_i=\sum_{x\in F_i}r(x)^2$, where $r$ is the current residual. If $R-\sum_i E_i>0$, retain strict positivity while fixing one bit at a time. The quantity adds over the two children, and is nonpositive at every violating singleton. Check the recovered assignment. Otherwise some $E_i\ge R/m$ for $m$ regions. Adding $1_{F_i}r$ would allow a drop of at least $E_i$, since that much squared error is removed before refitting. Expanding this correction by restricting the previous terms can double their count. The lower bound explains why a proof that charges only for the drop overlooks essential work.

## 2. A family and a frequency test

Use a connected loopless cubic multigraph on $2n$ vertices, $m=3n$ edges. Require every vertex subset of size $n-1$ or $n$ to have at least $d=\lfloor n/100\rfloor$ crossing edges. For existence take three independent random perfect matchings between two sets of $n$ vertices. For a fixed bisection with $a$ left vertices inside, a random matching maps those vertices to a uniform $a$-subset of the right side. Cut size is its symmetric difference from the included right vertices. If a matching cuts at most $n/50$ edges, $0.49n\le a\le0.51n$, and its probability is at most
$$
 \frac{\sum_{j\le n/50}\binom nj}{\binom na}
 \ \le\ (n+1)2^{n(H_2(.02)-H_2(.49))},
$$
by the elementary binary entropy estimates. The cube of this probability times $4^n$ tends to zero. A set of size $n-1$ can be padded to a bisection at a cost of at most three more edges. Disconnection has probability at most $\sum_{1\le a\le n/2}\binom na^{-1}=o(1)$ by counting matched pairs of left and right subsets. Thus the required graphs exist for all sufficiently large $n$. This is an existence argument for hard instances. The certificate generator works from any supplied graph of the stated type without searching for expansion.

Give each vertex a charge $b_v$ with odd total. The base constraint at $v$ says that the XOR of its incident edge bits is $b_v$. Every edge occurs twice, so these are Tseitin contradictions. For a vertex set $S$, let $\partial S$ be its edge cut and $\sigma_S=(-1)^{\sum_{v\in S}b_v}$. Write $\chi_D(y)=(-1)^{\sum_{e\in D}y_e}$ and set
$$
 H(y)=\sum_{|S|<n}\sigma_S\chi_{\partial S}(y).
$$
All these cuts are distinct, because equal cuts differ by the empty or full vertex set in a connected graph. Under uniform edge bits, $\mathbb EH=1$ and $\mathbb EH^2\le 2^{2n}$.

If a function $f$ is supported on failure at vertex $v$, the terms for $S$ and $S\triangle\{v\}$ cancel pointwise in $Hf$ whenever both sets have size below $n$. The only unpaired terms have $|S|=n-1$ and $v\notin S$. Thus $\mathbb E Hf=0$ whenever the Walsh frequencies of $f$ all have weight less than $d$. If this holds for all columns then Cauchy–Schwarz forces total squared error at least $2^{m-2n}\ge1$. The argument is the cut-based dual behind classical Tseitin degree lower bounds. The question is how to enforce its frequency condition on a signed CNF.

## 3. Hide each edge among four data bits

Use four data bits $x_{e,j}$, four selector bits $s_{e,j}$ and a split bit per edge. Pairwise exclusions and two clauses $(s_0\lor s_1\lor b)$, $(s_2\lor s_3\lor\neg b)$ require exactly one selector. The selected data bit represents the edge. At each vertex, order the edges $e,f,g$. For each pair $i,j$ enforce $z_{ij}=x_{e,i}+x_{f,j}$ by four ternary clauses. Require $s_{e,i}\land s_{f,j}\Rightarrow t_{ij}$ and $t_{ij}\land s_{g,k}\Rightarrow h_{ijk}$. Finally $h_{ijk}$ implies $z_{ij}+x_{g,k}=b_v$ by two ternary clauses. No clause exceeds width three. This is exactly [hidden_edges.py](hidden_edges.py).

Any satisfying assignment projects to a base assignment. Conversely for fixed addresses $J$ (one position per edge), set the selectors, split bits and conjunction gates canonically and compute **every** raw XOR gate. This is an affine embedding of all $4m$ data bits. Its linear part is independent of the addresses. Every input failure pulls back either to the empty set or to a subset of failure of the associated base vertex on the selected bits. A base model lifts by this same rule. These embeddings for distinct addresses have disjoint images.

## 4. Term lower bound with unrestricted coefficients

Choose each address independently and uniformly. Then fix the $3m$ unselected data bits independently and uniformly, leaving the $m$ selected bits free. Pull a proposed affine column back to the full data space before fixing these bits. It is empty or given by equations with a fixed normal row space $W$, of rank $r$, and address-dependent right sides. Let $s$ count the data coordinates touched by any vector of $W$.

**Sparsity condition for this part.** Require $s\le2r$ for each column. This includes every coordinate subcube in the original variables, because every coordinate after the embedding is constant, a single data bit, or an XOR of two data bits. A basis drawn from the substituted equations thus touches at most $2r$ positions. No normal restriction is used in Section 5.

Write $Z$ for the number of touched positions selected. This is a sum of independent indicators with mean $s/4\le r/2$. Fixing noise projects the normal space onto the live coordinates, so the surviving normal rank is at most $Z$, and all frequencies have weight at most $Z$. In fact an affine indicator has Walsh frequencies precisely in its normal space, by expanding each equality as a half sum of characters.

If $2r<d$, high frequency is impossible. Otherwise
$$
 \Pr[Z>7r/8]\le 2^{-7r/8}\mathbb E2^Z
 \le 2^{-7r/8}\exp(r/2)\le e^{-r/10}.
$$
For addresses with $Z\le7r/8$ the chance that the slice is even nonempty is at most $2^{-r/8}$. Indeed if the rank on the live coordinates is $p$, exactly a fraction $2^{p-r}$ of noise words are consistent for a nonempty affine space, by counting fibers. Consequently any fixed column has probability at most $e^{-d/20}+2^{-d/16}$ of surviving with a frequency of weight at least $d$.

A union bound implies that any list of fewer than the reciprocal of this quantity admits a common slice where all terms have low frequency or vanish. Section 2 applies on that slice. The squared error on the original cube includes the error of the slice. This proves the first bullet. It includes arbitrary choices of supports made with full knowledge of the input.

**A failed extension and its repair.** Fixing noise projects the normal space. Averaging noise intersects the normal space with the live coordinate space. For example $x_1+x_2=0$ restricted at $x_2=0$ still tests $x_1$, whereas averaging $x_2$ gives the constant $1/2$. The [replay](phase-barrier-experiments.json) found different spectra in 270 of 384 small trials. The proof above uses projection and a support bound. The next proof uses averaging and gets a different conclusion.

## 5. Arbitrary affine indicators

Average over addresses and **all** data, letting $H$ use only the selected bits. The mean is still one and the second moment is at most $2^{2n}$. For any proposed residual with $R<1$, the mean of its square on these $4^m 2^{4m}$ distinct canonical assignments is below $2^{-6m}$. Hence $|\mathbb E Hr|<2^{n-3m}$.

For a fixed column of data rank $r$, condition only on the addresses. By the cancellation in Section 2 only the boundary cuts can contribute. Each corresponding Walsh coefficient has magnitude zero or $2^{-r}$. A nonzero contribution requires the cut lifted to the selected positions to be a vector of $W$. Each particular vector of $W$ can correspond to at most one such small-side cut, by connectedness. It needs at least $d$ specified independent address choices to match. Summing over the $2^r$ vectors of $W$ gives
$$
 |\mathbb E H1_A|\le 2^{-r}2^r4^{-d}=4^{-d}.
$$
This reasoning permits the right sides and the signs of the Fourier coefficients to depend on the addresses. By linearity and the triangle inequality,
$$
 \sum_j |c_j|\ \ge\ (1-2^{n-3m})4^d .
$$
Weights of exponential magnitude can have polynomial bit length. A polynomial-size, badly conditioned affine representation remains a possibility. The estimate does exclude all short inclusion-exclusion certificates having polynomial total weight, and all short disjoint affine partitions.

## 6. Linear upper bound by changing the representation

At each vertex put $Q_v=b_v+\sum_{e\ni v}\sum_j s_{e,j}x_{e,j}$ over the binary field. These quadratics XOR to one on the **entire** cube, even when the auxiliary gates are wrong. We construct a disjoint list of subcubes per vertex covering every assignment with $Q_v=1$. Each subcube has one named false parent clause.

* Take the first invalid address among the three. Branch on the four selector bits of each address through this one. For multiple ones choose the first offending pair. For no ones split on the extra bit to identify the failed clause. This uses $(1+4+16)(11+2)=273$ cells.
* With valid addresses there are 64 choices. Test the selected $t$ then the selected $h$. If either is false we have a named failure. Otherwise branch on the two selected data bits at the first two edges. An incorrect $z$ falsifies its own clause. If $z$ is correct, $Q_v=1$ falsifies the corresponding final clause. This adds $64(2+4+4)=640$ cells.

Let $P_v$ be the XOR of earlier quadratics in vertex order. For each of these 913 cells $A$ use the two columns in
$$
 \tfrac12 1_A\big((-1)^{P_v}-(-1)^{P_v+Q_v}\big).
$$
Summing over cells removes the indicator because they are disjoint and cover the support of the difference. Summing over vertices telescopes to one. Both phases are quadratic. This proves the third bullet. The verifier independently checks containment, disjointness, local coverage by exact quadratic counts, and final XOR. It does not rely on trusting the generator's graph interpretation.

## 7. How much survives beyond this family?

[Quadratic consequences of a packing](PACKING-AND-SUM.md) gives an algorithm for discovering the full space of justified quadratic equations given disjoint cells. It also gives a three-copy obstruction to this style of discovery. [The weight barrier](PHASE-WEIGHT.md) limits even arbitrary signed quadratic phases on different instances. Neither paper asserts that short general certificates can be found on all inputs.

The [replay](phase-cover-experiments.json) checked both charge parities on 2, 4 and 8 vertices. The 8-vertex instance has 876 variables, 2,272 clauses and 14,608 terms on the UNSAT side. These small graphs test construction and verification. The asymptotic lower bound uses the expansion premise separately. The replay also checks 48 exact Gram projections including dependent columns and 1,968 prefix energies against direct values. On 42 small signed inputs including a pigeonhole contradiction, six rounds of single additions left two open, and pairs left one. A failed budget is always inconclusive.

**Formal scope.** [PhaseCover.lean](PhaseCover.lean) proves cancellation from a frequency permutation with the stated sign transport, the residual bound given Parseval and dual hypotheses, the stopping implication, telescoping, a partial-pairing identity, a coefficient inequality and the quotient-lift principle. The expander construction, Walsh instantiation, probability estimates, compiler and complexity analysis remain written arguments. The Lean file does not establish the full lower bounds.

**Attribution.** This is AI-assisted work for intersection-certificates. Related results include [Filmus, Hirsch, Riazanov, Smal and Vinyals on Hitting and Hitting(⊕)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.48), [lifting via stifling](https://arxiv.org/abs/2211.17214), [classical Tseitin algebraic degree arguments](https://www.cs.cornell.edu/~sabhar/publications/iaspcmi-proofcomplexity00.pdf) and [low-rank stabilizer decompositions](https://arxiv.org/abs/1808.00128). The existing affine partition lower bounds motivated checking the signed, overlapping, approximate model separately. The elementary dual, lifting and phase techniques have substantial precedents. The precise separation and constructions above are offered for independent comparison and review. Priority has not been established.
