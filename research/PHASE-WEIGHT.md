# An exponential coefficient requirement for signed quadratic phases

[First separation](PHASE-COVER.md) · [Direct solver](block_sum.py) · [Finite checks](check_phase_barrier.py) · [Lean inequalities](PhaseCover.lean)

## 1. The model and conclusion

For an ordinary signed CNF, consider columns $f_j=1_{A_j}(-1)^{Q_j}$, with arbitrary binary affine flats $A_j$ contained in individual falsifying regions and arbitrary binary quadratics $Q_j$. There are no restrictions on locality, overlap, order or number of variables in a phase. Coefficients $c_j$ are real. As before $R$ is the sum over assignments of $(1-\sum c_j f_j)^2$.

**Theorem B (written argument).** There is an unbounded family of unsatisfiable CNFs of width 36 on $36n$ variables and $O(n)$ clauses for which $R<1$ implies
$$
  \sum_j |c_j|\ \ge\
   (1-2^{-16n}) (3/4)^{12}
   \left(\frac{268435456}{244140625}\right)^n / 2 .
$$
A deterministic algorithm decides both charge parities of these instances in polynomial bit complexity directly from their signed clauses, recovering a model whenever one exists. The analytic family has a very large absolute constant in its clause count. We tested the building blocks and a smaller degree-two version of the solver, without generating a degree-twelve graph's entire truth-table encoding.

This excludes a universal polynomial term bound with polynomially bounded coefficients in this convention. It also excludes bounded-weight telescoping for these columns. An exponential coefficient can be written in linearly many bits. The theorem leaves open both unrestricted coefficient size in a polynomial-bit budget and algorithms using other representations.

## 2. A correlation estimate

Let $D$ consist of $k$ disjoint triples of bits, let $C_D$ be the sum modulo two of their cubic monomials, and give all input bits the uniform law. Then for any quadratic $Q$ (possibly coupling different triples and additional variables) and affine flat $A$,
$$
 \left|\mathbb E\,1_A(-1)^{C_D+Q}\right|\le \rho^k,\qquad \rho=3/4.
$$

First omit $1_A$. Square the bias by taking independent uniform $x$ and $x+h$. For fixed $h$, the phase difference has degree at most two. Its polar matrix is block diagonal. The derivative of $xyz$ in direction $(a,b,c)$ has quadratic part $a yz+b xz+c xy$, of polar rank two for a nonzero direction and zero otherwise. The derivative of $Q$ contributes only affine terms. A quadratic sign of polar rank $r$ has absolute bias at most $2^{-r/2}$, since squaring its bias again leaves only shifts in the polar radical after averaging the linear characters. Thus the squared original bias is bounded by the product over triples of $(1+7/2)/8=9/16$. Taking the square root proves the claim. Expanding a nonempty flat indicator of codimension $s$ as $2^s$ signed characters with coefficient magnitude $2^{-s}$ gives the same bound by the triangle inequality. The empty case is immediate.

This is a direct derivative argument in the tradition of [higher-order Fourier analysis](https://cseweb.ucsd.edu/~slovett/files/survey-higher_order_fourier.pdf). No inverse theorem or separation assumption is required. The [small replay](phase-barrier-experiments.json) checks every quadratic on a single triple and a sample of coupled quadratics on two and three triples.

## 3. Weighted bisections

Use a bipartite multigraph given by 12 independent uniform perfect matchings between two sets of $n$ vertices. Parallel edges have separate variables. We need a connected graph with
$$
 \sum_{|S|=n}\rho^{|\partial S|}\le 2\theta^n,\qquad
 \theta=4(25/32)^6=244140625/268435456<1 .
$$

Fix a bisection $S$. Exchange sides if necessary so there are $a\le n/2$ included left vertices and $n-a$ included right vertices. In one matching let $J$ count the images of those $a$ left vertices landing outside the included right vertices. The cut size is $n-2a+2J$. The images are a uniform subset of size $a$. Put $p=a/n$. We have
$$
 \mathbb E\rho^{n-2a+2J}
 \le \rho^{n-2a}(1-p+p\rho^2)^a
 \le ((1+\rho^2)/2)^{n/2}.
$$
For the first inequality take the mean of products of $a$ distinct numbers drawn from $a$ copies of $\rho^2$ and $n-a$ copies of one. Replacing two entries by their common average preserves their sum and increases their product, so cannot decrease the mean. Iteratively averaging the largest and smallest converges to the constant list, as witnessed by decreasing sum of squared deviations.

For the second inequality write $c=1-\rho^2$ and consider the log per vertex on a side, $g(p)=(1-2p)\log\rho+p\log(1-cp)$. It is concave and $g'(1/2)=-\log(1-c)+\log(1-c/2)-c/(2-c)\ge0$. Indeed $\log((1-c/2)/(1-c))\ge 1-(1-c)/(1-c/2)=c/(2-c)$. Hence the maximum over this interval occurs at $1/2$.

Raise the bound to the twelfth power and sum over at most $4^n$ bisections. The expected sum is at most $\theta^n$. Markov's inequality and the same connectivity estimate as in [Section 2 of the first note](PHASE-COVER.md#2-a-family-and-a-frequency-test) give the desired connected graph for sufficiently large $n$. This counts each vertex subset separately. No optimization over graphs is used by the solver.

## 4. Signed instances and the dual test

Place three independent bits on each edge, with edge value the product of its bits. At vertex $v$ require the XOR of its twelve incident edge values to equal $b_v$. Encode this condition by one full-scope clause for every wrong local word. There are at most $2^{36}$ clauses per vertex and exactly $36n$ variables. An odd charge vector makes the system impossible by summation. The set of even-charge instances gives positive examples because every consistent edge bit can be realized independently and the graph is connected.

For vertex sets $S$ use the same test as before but now evaluated on the cubic edge values:
$$
 H(x)=\sum_{|S|<n}(-1)^{\sum_{v\in S} b_v+C_{\partial S}(x)} .
$$
The edge values are biased. To ensure $\mathbb EH\ge1$, choose a single charged vertex uniformly. For each $S$ the average charge sign is $1-|S|/n>0$, and $\mathbb E_x(-1)^{C_{\partial S}}=\rho^{|\partial S|}$. The empty term contributes one. Some single charge therefore has the required mean. Fix it henceforth.

For a column supported on a failed clause of vertex $v$, pair $S$ with $S\triangle\{v\}$ whenever both appear. The two contributions cancel even for a phase coupling every variable. All remaining sets have $n-1$ vertices and omit $v$. Adding $v$ maps them injectively to bisections and changes cut size by at most 12. The correlation estimate gives
$$
 |\mathbb E H f_j|\le
 \sum_{\substack{|S|=n-1\\v\notin S}}\rho^{|\partial S|}
 \le 2\rho^{-12}\theta^n .
$$
Since $|H|\le2^{2n}$ and the mean squared residual is below $2^{-36n}$, the residual correlation has magnitude below $2^{-16n}$. Linearity and the triangle inequality prove Theorem B. [PhaseCover.boundary_only and mass_bound](PhaseCover.lean) formalize the paired cancellation and coefficient inference under their displayed hypotheses. The derivative bound, graph averaging and instantiation are written mathematics.

For $K$ terms the Euclidean norm of the coefficient vector must be at least the displayed lower bound divided by $\sqrt K$. Thus exact rational arithmetic is especially important. This inference neither rules out such coefficients nor supplies them.

## 5. How to bypass the weight obstruction

One can telescope using signs of sums of **disjoint cubic monomials** instead. Prefix products remain in that class because XOR cancels identical monomials. Their sums over coordinate subcubes factor over triples. The vertex's failed clauses form a disjoint partition of its local violations. Taking the previous prefix sign on each such clause and summing over vertices gives the constant one by the same telescoping identity. These are linear many terms in the size of the signed formula, with coefficients one. Arbitrary cubic phases or arbitrary affine restrictions need not have this factorization.

There is a more direct route that requires no phase certificate. Group the clauses by identical scope. The grouped failure bit at each vertex is the XOR of its incident products and its charge. Distinct vertices have distinct scopes on a connected graph with more than two vertices. The mixed second differences recover precisely the separate triples. Each triple contributes either zero or the incidence vector of its edge. Every such list is a subspace. [The reconstruction algorithm](PACKING-AND-SUM.md) detects inconsistent offsets by linear elimination and lifts a witness in the consistent case. It needs no graph, edge labels or charge assignment as extra input.

This is AI-assisted research for review. The total-weight model and stopping rule are essential to the claim. Lower bounds for exact stabilizer rank in other state families, including [Liu and Zhou's preprint](https://arxiv.org/abs/2612.02236), are a different question. This proof does not invoke those results or assume their tensor dependencies.
