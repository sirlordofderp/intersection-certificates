# Encoding arbitrary SAT with almost full polar rank

The [subsequent contraction theorem](NORM-CONTRACTION.md) recovers the hidden source directions and affine offset from the coefficients of this construction. A modified construction preserves the same polar-rank promises while destroying the nontrivial simultaneous self-adjoints used for recovery.

**Theorem.** Fix $0<\varepsilon\le1$. There is a deterministic polynomial-time, witness-preserving reduction from unrestricted signed CNF-SAT to a prescribed target of a binary quadratic map on $N$ variables with $M$ outputs. Every nonzero linear combination of its output equations has polar rank $r$ satisfying **both**
$$
 r\ \ge\ N-N^\varepsilon,\qquad r\ \ge\ 2M-M^\varepsilon .
$$
Every original satisfying assignment has exactly one extension. Every solution of the target projects to an original satisfying assignment. The assertions include unsatisfiable inputs. Thus prescribed-target feasibility under these rank promises is NP-hard. On promised inputs a proposed solution is verifiable in polynomial time.

This gives an unbounded answer to a difficulty first seen on a [24-variable positive example](COLLECTIVE-PROJECTION.md). Searching for a low-rank equation, even among *all* linear combinations and after changing coordinates, cannot be a universally available progress step for explicit quadratic targets. The reduction preserves the full decision problem. It gives no superpolynomial running-time lower bound for SAT and no polynomial-time decision procedure. [Implementation](high_rank_padding.py) · [Formal algebra](HighRankPadding.lean) · [Independent finite checks](check_high_rank_padding.py)

## The construction

Start with an arbitrary binary quadratic map $F:\mathbb F_2^n\to\mathbb F_2^m$ and a supplied target $t$. Choose a power of two $s\ge\max(2,m)$, put $K=\mathbb F_{2^s}$, and choose $e\in K$ of absolute trace one. Let $\pi:K\to\mathbb F_2^m$ be the projection onto the first $m$ basis coordinates. In the expanded problem we prescribe
$$
 G(x,u,v)=\left(u^2+uv+e v^2,\quad F(x)+\pi(u^2v)\right)=(0,t),
 \qquad u,v\in K .
$$
Here $N=n+2s$ and $M=m+s$. Squaring is binary-linear and field multiplication is binary-bilinear. In particular $u^2v$ is quadratic in the *binary* variables. All output coordinates have Boolean degree at most two.

**Witnesses.** The trace of $a^2+a$ vanishes for every $a\in K$. Thus $T^2+T+e$ has no root in $K$. If the first output of $G$ is zero and $v\ne0$, division by $v^2$ would give such a root. With $v=0$, the first output forces $u=0$. Hence
$$
          G^{-1}(0,t)=\{(x,0,0):F(x)=t\}.
$$
The equality controls the whole target fiber, including the empty fiber. Composing with the [signed CNF compiler](quadratic_witness.py) preserves the same property for original assignments, since its multiplication gates are uniquely determined. The zero padding is visible in the displayed presentation. Removing it recovers precisely the original problem.

## Why every scalar equation has high rank

For a scalar Boolean quadratic $f$ its polar form is $B_f(p,q)=f(p+q)+f(p)+f(q)+f(0)$. Rank means the rank of this binary bilinear form. The absolute trace pairing $(a,b)\mapsto\operatorname{Tr}(ab)$ on $K$ is nondegenerate: if $a\ne0$ then $b=e/a$ gives trace one. It therefore represents every binary linear functional on $K$.

A scalar combination of the new equations restricts on the padding variables to
$$
  \operatorname{Tr}\big(a(u^2+uv+e v^2)+b u^2v\big)
$$
for unique $a,b\in K$, with $b$ in the dual image of $\pi$. Because $\pi$ is onto, a nonzero output combination gives $(a,b)\ne(0,0)$. Its polar on the two $K$ coordinates has zero diagonal blocks. The cross block pairs $v$ with the binary-linear operator
$$
                         L_{a,b}(u)=a u+b u^2.
$$
Its kernel has at most two elements: a nonzero root must solve $a+bu=0$. If exactly one coefficient is nonzero, the kernel is trivial. If both are nonzero, its elements are $0,a/b$. By the trace pairing the polar matrix has the form
$$
                  \begin{pmatrix}0&D\\D^\mathsf{T}&0\end{pmatrix}
$$
with $\operatorname{rank}D=\operatorname{rank}L_{a,b}$. Its rank is $2s$ or $2s-2$. The original variables have no cross terms with the new ones, so adjoining their polar block cannot reduce this rank. This argument applies simultaneously to all $2^M-1$ nonzero combinations without the algorithm enumerating them. Invertible affine changes of input and invertible output recombinations preserve the minimum rank.

**Deducing the promises.** The loss relative to $N$ is at most $n+2$, and the loss relative to $2M$ is at most $2m+2$. For $d=\lceil1/\varepsilon\rceil$, choose $s$ as the smallest power of two at least $(2n+2m+4)^d$. Then $N^\varepsilon\ge n+2$ and $M^\varepsilon\ge2m+2$. For example, quadratic growth of $s$ gives $r\ge N-\sqrt N$ and $r\ge2M-\sqrt M$ under the same reduction. The algorithm accepts the chosen $s$ explicitly; its smaller default gives the unscaled guarantee $2s-2$.

## A subspace the coefficients still reveal

There is a positive invariant under a hidden change of coordinates. Take $s>m$, and for an input direction $h$ let $D_h$ be the linear map $z\mapsto B_G(h,z)$ into the *full output space*. Then the original input directions, as a subspace of the padded input, are **exactly**
$$
                      H=\{h:\operatorname{rank}D_h<s\}.
$$
Indeed, if the padding part of $h$ is zero, only the original $m$ output components contribute. If its padding part $(u,v)$ is nonzero, the norm component of $D_h$ is $(x,y)\mapsto uy+xv$, which maps onto the whole $s$-dimensional field. Thus the rank is at least $s$. This argument survives invertible input and output mixing and affine translations of the input. One binary elimination tests any given direction in polynomial time. The replay checks the equality on every one of the 2,048 directions of a disguised example.

A polynomial-cost membership test can require exponentially many black-box queries to produce a basis. For a uniformly chosen $n$-dimensional subspace ($n\ge1$) of $\mathbb F_2^N$, a fixed nonzero vector belongs to it with probability $(2^n-1)/(2^N-1)$. Follow the all-negative transcript of a deterministic membership algorithm, treating zero separately. If the number of nonzero queries plus one is below the reciprocal of this probability, a union bound gives some subspace missing every one of those vectors. That transcript defeats the algorithm. Every subspace of this dimension is an input-coordinate image of $H$. Hence in this query model worst-case discovery can require exponentially many probes in $N-n$. The actual algorithm sees the full coefficient matrices and can use more than membership queries. A basis for the directions would still leave the offset of the feasible slice and the original SAT decision to resolve.

## Comparison with the surjectivity threshold

There is a reason to compare with $2M$ as well as $N$. If every nonzero scalar polar of a binary quadratic map has rank at least $2M$, **every target is attained**. Here is a short counting proof. For a scalar quadratic $f$ let $S_f=\sum_x(-1)^{f(x)}$. Expanding $S_f^2$ with $h=x+y$ gives an inner sum in $x$ equal to zero unless $h$ lies in the polar radical. Each surviving term has magnitude $2^N$, so $|S_f|\le 2^{N-r/2}$. Expanding the indicator of $G(x)=t$ in binary output characters, the constant character contributes $2^N$. At rank at least $2M$, the other terms together have magnitude at most $(2^M-1)2^{N-M}<2^N$. The fiber count is positive.

The padding theorem puts general decision instances within a sublinear additive distance of this sufficient threshold. It leaves open what follows from a *constant* additive shortfall and how to recover a witness efficiently under stronger rank promises. The counting argument itself only proves existence. This also explains why almost full rank as a fraction of the variables can coexist with absent targets when the number of prescribed outputs grows.

## Uniform construction and bit cost

The implementation builds a fixed tower by adjoining a root $\theta$ of $T^2+T+e$ whenever the current field degree doubles. Start in $\mathbb F_2$ with $e=1$. The relative trace of $a+b\theta$ is $b$, since conjugation sends $\theta$ to $\theta+1$. Thus taking the top basis element in each new tower level supplies the next trace-one element. This constructs fields deterministically at every requested power-of-two degree without searching for an irreducible polynomial or storing the field's elements.

Tower multiplication at degree $s$ uses at most four multiplications at degree $s/2$ and linear-size binary operations. Even allowing quadratic bookkeeping per node, $O((s+1)^3)$ bit operations per multiplication suffices. Evaluating the padding coordinates takes a constant number of these operations. The compiler interpolates the quadratic map on the zero vector, single basis vectors and their pairwise sums. It uses $O((s+1)^2)$ evaluations and then copies the original coefficients into a disjoint block. All stored coefficients have at most $M$ bits, and there are $O((N+1)^2)$ positions. A conservative bound including explicit output, index handling, scans of coefficient tables and witness projection is $O((n+m+2s+2)^8)$ bit operations and polynomial space. With signed input length $L$ counted as in the [compiler audit](SIGNED-BOUND-AUDIT.md), $n+m=O(L+2)$. For fixed $d$ this yields $O((L+2)^{8d})$ for the reduction including the compiler. No target evaluation, search or witness count is hidden inside this construction. This bound concerns the reduction only.

## Verification and attribution

Nine Lean statements check the nonsplit norm test, exact padded fiber, both field-valued polar expansions, norm-direction surjectivity, the trace-adjoint calculation, the binomial root restriction and the four-point radical bound. The combined theorem derives both the fiber identity and the radical bound for a finite field of characteristic two given an additive binary trace invariant under squaring and an element with nonzero trace. It derives square surjectivity and trace-pairing nondegeneracy internally. The tower, trace identification, matrix rank conversion, encoding length and complexity-theoretic corollaries have written proofs above. [Lean source](HighRankPadding.lean)

The independent matrix oracle constructs the actual Boolean polar matrices from the generated coefficients, forms every nonzero combination and runs binary elimination. At $s=8$ it checks all **65,535** matrices: 510 have rank 16 and 65,025 have rank 14. It also checks the smaller degrees 2 and 4. Separately, exhaustive evaluation of every two-input/two-output map and every target gives **1,024** target fibers, including **324** empty ones. Every padded solution set agrees point-for-point with its specified extension. Signed satisfiable and unsatisfiable fixtures exercise the composition with the SAT compiler. [Replay](check_high_rank_padding.py) · [Results](high-rank-padding-experiments.json) · [Pinned verification](../verification.json)

The cross-block operators are the two-term linearized polynomials used in classical rank-metric coding. Finite-field norms, trace duality and the quadratic Walsh bound are standard. The contribution investigated here is their combination with a zero-forcing norm to preserve every prescribed fiber of an arbitrary SAT reduction while simultaneously imposing the two minimum-rank promises. Priority for that precise reduction has not been established. Related literature treats high-rank codes of forms and other restrictions of the multivariate quadratic problem. [Gabidulin (1985)](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=967&wshow=paper) · [Schmidt (2020)](https://archive.numdam.org/articles/10.5802/alco.88/) · [The regular multivariate quadratic problem](https://link.springer.com/article/10.1007/s10623-025-01717-6)

**Next research test.** A target-specific algorithm should recognize that a *joint* system of high-rank norm coordinates can force an entire subspace of variables to zero. After an unknown change of coordinates this requires finding the forced restriction with a polynomial construction and proving which witnesses lift. Even perfect removal of this padding leaves the original arbitrary target. Unrestricted completeness still requires a strictly progressing operation on that remainder or a different complete method.
