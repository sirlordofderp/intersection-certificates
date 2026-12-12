# Hidden paired variables and a single prescribed bit

A family of quadratic systems admits a deterministic affine formula for a preimage of **every** target, even after the variables and equations have been mixed. The construction works when the previous [constant-derivative contraction](COLLECTIVE-JOIN.md) has nothing to remove. However, asking whether a particular target has *any* preimage with **one input bit fixed to zero** is NP-complete on the same family. The reduction even supplies a right inverse.

[Python](paired_section.py) · [Lean](PairedSection.lean) · [Replays](check_paired_section.py) · [Results](paired-section-experiments.json) · [Repository audit](../verification.json)

## 1. The positive theorem

Let $x,y\in\mathbb F_2^m$. In some unknown affine input and output coordinates suppose the given map is
$$
 F_i(x,y)=x_i y_i + (A y)_i + Q_i(x),\qquad 1\le i\le m.
$$
The binary matrix $A$ is arbitrary. The $Q_i$ are arbitrary Boolean quadratics, including affine and constant terms. Input and output disguises are independently invertible and may include translations. The algorithm receives only the coefficients in the displayed input and output coordinates.

**Theorem.** One can deterministically construct $b$ and a binary matrix $H$ such that
$$F(b+Ht)=t\qquad\text{for every target }t$$
in the supplied coordinates. A conservative bound is $O((n+m+2)^{18})$ bit operations for the quadratic algorithm with $n=2m$ inputs. The solver verifies a returned section even outside the promise. It may decline a map outside the promise. The same conclusion holds for arbitrary fixed-degree $Q_i$ given the explicit squarefree coefficient list of the disguised map, with the cost account in Section 4.

The quadratic case has zero common polar radical. Testing against the $y_i$ axes forces every $x_i$ component of a radical vector to vanish. Testing against the $x_i$ axes then forces every $y_i$ component to vanish. The polars are independent by their private $x_i y_i$ entries. Thus neither step of [the previous contraction](COLLECTIVE-JOIN.md#4-a-polynomial-way-through-the-same-family) can start. No small-output cutoff is needed here.

If coordinates are known, fix $x$ to make $A+\operatorname{diag}(x)$ invertible. Choose entries from first to last, preserving nonsingularity of the leading principal block. At each step the determinant changes by the previous nonzero determinant when the new diagonal bit is toggled. Then solve for $y$ as an affine function of $t$. The main issue is how to get suitable directions from the disguised coefficients.

## 2. Recovering the directions by linear equations

Write $V$ for input space, $W$ for output space, and
$$ B(v,u)=F(v+u)+F(v)+F(u)+F(0). $$
In the quadratic case this map is bilinear. Let $C_i(u)$ be the covector $v\mapsto B_i(v,u)$. Consider **all symmetric bilinear forms** $T$ on $V^*$ satisfying
$$
 T(C_i(u),C_j(v))=T(C_j(u),C_i(v))\qquad\text{for all }i,j,u,v. \tag{1}
$$
It suffices to impose these linear equations on coordinate axes. For a square $T(a,b)=a(h)b(h)$ this is exactly vanishing of the two-by-two minors of $B(h,-)$. We never search for such squares inside the kernel.

Instead, for each basis solution $T$ and each input axis $u$ form the output matrix
$$ M(T,u)_{ij}=T(C_i(u),C_j(u)). $$
Let $\mathcal M$ be their span. In characteristic two the expression is additive in $u$, by symmetry of $T$ and (1). Thus the span is independent of the chosen input basis. Under an output change $P$, the matrices change by congruence $M\mapsto PMP^\top$. In particular (1) is intrinsic.

**Mixed-minor lemma.** In the promised coordinates $\mathcal M$ is precisely the diagonal matrices. In the displayed coordinates it is the span of $q_i q_i^\top$ for a basis $q_i$ of hidden output axes.

**Proof.** First shear $y_i$ by a linear form in the $x_k$ to absorb all terms $x_i x_k$ in $Q_i$. This only changes affine terms elsewhere. Write $X_i,Y_i$ for coordinate covectors and $e_i,f_i$ for the $x_i,y_i$ axes. Then
$$
 C_i(f_i)=X_i,\quad C_i(f_j)=0\ (j\ne i),\quad C_i(e_i)=Y_i,\quad
 C_i(e_k)\in\operatorname{span}\{X_l:l\ne i,k\}\ (i\ne k).
$$
Substituting $u=f_l$ into (1) gives $T(X_l,C_j(v))=0$ whenever $l\ne j$. In particular distinct $X$ covectors pair to zero. For $i\ne j$ the entry $M_{ij}$ vanishes on every $f_k$. On $e_i$ the second covector excludes $X_i$, so the entry vanishes by symmetry and the preceding identity. The same holds on $e_j$. On any other $e_k$, expand $C_i(e_k)$ in the $X_l$. Every term with $l\ne j$ pairs to zero with $C_j(e_k)$. The term with $l=j$ also pairs to zero since $C_j(e_k)$ excludes $X_j$. This proves the upper inclusion, even for kernel elements that are not squares. For the reverse inclusion take the square of evaluation at $f_i$ and $u=e_i$. This produces the $i$th diagonal unit. The [Lean lemma](PairedSection.lean) `mixed_rigidity` checks the off-diagonal argument on the entire input space under the displayed column hypotheses.

**Extracting axes.** Over the binary field the diagonal of $qq^\top$ is $q$. Thus each vector $z$ is the diagonal of a unique matrix $M_z$ in $\mathcal M$. The algorithm verifies this property by elimination. For each displayed coordinate $j$ form the operator $z\mapsto M_z e_j$. On a hidden axis $q_i$ this acts by the bit $(q_i)_j$. Split the current space into the images of this operator and its complement, then repeat in each part. Under the promise the parts are spans of axes with identical signatures so far. Distinct nonzero axes have different signatures. At the end there are exactly $m$ lines. The code checks the summed dimensions at each round to bound unsuccessful attempts, and verifies the final basis.

**Lifting axes to directions.** For each recovered $q_i$ solve the homogeneous linear conditions $B(v,V)\subseteq\langle q_i\rangle$. The space contains $f_i$. After the shear, any such $v$ has zero $x_j$ and $y_j$ components for $j\ne i$, by testing the $j$th output on $f_j,e_j$. Choose a direction $v_i$ with nonzero
$$ B(v_i,u)=q_i\lambda_i(u). $$
Its functional $\lambda_i$ is nonzero and supported on the $i$th pair. Different pairs give independent functionals and $B(v_i,v_j)=0$. These conclusions survive the disguises. The implementation verifies the independence and orthogonality directly.

## 3. One translation coordinates all columns

Write the columns $F(v_i)+F(0)$ in the recovered $q$ basis to obtain a matrix $D$. At a base point $b_0$ the increment along $v_i$ becomes
$$ F(b_0+v_i)+F(b_0)=F(v_i)+F(0)+q_i\lambda_i(b_0). $$
Choose the diagonal of $D$ by the leading-block procedure in Section 1, and solve the independent $\lambda_i$ equations for one common $b_0$. On $b_0+\operatorname{span}\{v_i\}$ the map is affine because the cross polars vanish. Its column matrix is invertible by construction. Inverting and absorbing the offset gives the claimed $b,H$. See also the earlier [translated section identity](QuadraticWitness.lean).

The implementation recomputes the increments at the chosen base, checks independence, and checks all cross terms. These are sufficient certificates whether the hidden normal form exists or not. If a larger system is first contracted, the procedure can instead be used on its residual at the requested target, then lifted. This latter use promises a witness at that target. Generality of the affine formula only refers to the map where the section was certified.

## 4. Higher degree and bit complexity

For a general explicit squarefree map put
$$U=\{v:\Delta_vF(x)=F(x+v)+F(x)\text{ is affine in }x\}.$$
Compute it without searching over directions. Starting from the entire input, eliminate the degree $d-1,d-2,\ldots,2$ parts of the derivatives in order, where $d$ is the maximum degree. If all current derivatives have degree at most $k$, their degree-$k$ part is linear in $v$ on the current subspace. Indeed
$$\Delta_{v+w}F(x)=\Delta_vF(x+w)+\Delta_wF(x),$$
and translation leaves the highest allowed degree coefficients unchanged. Compute the coefficient vectors on a basis and take a kernel at each step. This proves exactness by induction. On $U\times V$ the same formula makes $B$ bilinear.

In promised coordinates $U$ contains the entire $y$ space and therefore equals $U_x\oplus Y$. Choose an $x$ basis adapted to $U_x$. In these coordinates every monomial of $Q$ of degree at least three avoids every $U_x$ coordinate. Otherwise differentiating in that coordinate leaves a unique monomial of degree at least two. Discarding the high terms therefore leaves $B$ on $U\times V$ unchanged. Returning to the old $x$ coordinates gives a quadratic map of the form in Section 1 with precisely the required restricted bilinear map.

Run (1) with $T$ defined on $U^*$ and each $C_i(u)$ restricted to $U$. Pullback by $V^*\to U^*$ extends any such bilinear form to a kernel solution for the quadratic map just constructed. Hence the upper inclusion in the mixed-minor lemma still holds. The evaluations at $f_i\in U$ still prove the lower inclusion. The chosen directions have affine derivatives, so orthogonality again gives a truly affine restriction by adding one direction at a time. The higher-degree algorithm does not require the hidden adapted basis.

**Cost.** Write $N=n+m+2$ with explicit dimensions. There are at most $N^2$ variables for (1) and $O(N^4)$ equations. Building their masks by schoolbook products of $O(N^2)$-bit integers is polynomial. Binary elimination with $O(N^2)$ pivots and even linear scans for pivot selection fits $O(N^{12})$ bit operations. There are at most $O(N^3)$ output matrices to form. Each uses at most $O(N^2)$ row products and inner products on vectors of length at most $N$. Diagonal elimination, at most $m$ rounds of subspace splitting with at most $m$ retained dimensions, $m$ direction kernels, diagonal completion by recomputing ranks, and the final certificate and inverse all fit $O(N^{18})$ bit operations and polynomial space. This conservative envelope includes failures. The optional call inside the quadratic solver only follows an unresolved contraction, incurs one further polynomial contraction, and fits the previous [signed and direct ledgers](PFAFFIAN-SLICES.md#5-cost-and-verification).

For $S$ explicit nonzero squarefree terms, one derivative expands at most $S2^d$ terms. At most $n$ basis derivatives per degree are needed, each coefficient has at most $m$ bits, and elimination uses at most $n$ pivots on at most $m n S2^d$ coefficient rows per degree. Even with linear table scans the entire implementation fits $O((N+S+2^d)^{18})$ bit operations and polynomial space in this same measure. This is polynomial for fixed degree or degree logarithmic in explicit length. No such claim follows for general high-degree succinct input.

## 5. A single bit can encode unrestricted SAT

**Theorem.** Given a map of the displayed paired form with $A=0$, a target, and even an explicit affine right inverse, deciding whether the target has a preimage with a specified input coordinate zero is NP-complete. The reduction uses target zero. For the constructed family the base has independent polar equations and no common polar radical. Alternatively, append just one rank-two quadratic output to the base and demand zero in every coordinate. The resulting polar equations remain independent with trivial common radical, and deciding this target is NP-complete as well.

**Reduction.** Compile an arbitrary signed CNF into $h$ quadratic zero tests on $n$ bits $z$. The [compiler](quadratic_witness.py) uses the product of the false bits for each clause, chaining fresh variables for intermediate products. Each satisfying assignment has a unique setting of these variables. Empty clauses give the constant-one test and unit clauses their false bit. Dimension, gate count and active names after compaction are linear in input length. The construction also works starting from any explicit quadratic target by translating it to zero.

Introduce $n$ complement bits $z'$ and add $n$ tests $1+z_i+z'_i=0$. Call all $d=h+n$ left sides $T_0,\ldots,T_{d-1}$. These complementary copies make the number of lifts uniform. Use first-half variables $x=(z,z',c_0,\ldots,c_d,l_0,\ldots,l_{d-1})$ and give **every** first-half bit its own second-half partner. Denote the partners of $c_i,l_i$ by $p_i,r_i$. Set the following residuals equal to zero, writing them as equations for clarity.
$$
\begin{aligned}
 z_i y_i&=0,\qquad z'_i y'_i=0,\\
 c_i p_i&= c_{i+1}\lor l_i &&(0\le i<d),\\
 l_i r_i&=T_i(z,z') &&(0\le i<d),\\
 c_d p_d&=0.
\end{aligned}
$$
Here $a\lor b=a+b+ab$. The base is exactly $x_i y_i+Q_i(x)$ with $m=2n+2d+1$ outputs. **For every target** $t$ an explicit right inverse is $x=\mathbf1$, $y=t+Q(\mathbf1)$. This valid choice misses every witness with $c_0=0$.

Now impose only $c_0=0$. The first control equation forces both $c_1=0$ and $l_0=0$. Inductively all controls and leaves vanish. The leaf equations then impose every $T_i=0$. Conversely any source solution extends by its complements, zero controls and leaves, and all partners zero. This proves both directions, and the low source bits recover a witness. For every true source assignment exactly one first-half bit in each complement pair is zero. Its partner is free, the other partner is forced, and all $2d+1$ control and leaf partners are free. Thus each assignment has exactly $2^{n+2d+1}$ extensions under the pin.

For the alternative version with $d>0$ append the output $c_0\lor p_d$ and demand zero. This is equivalent to the pin and additionally fixes one free partner, giving $2^{n+2d}$ lifts. Its sole quadratic term $c_0p_d$ is absent from every base row. Its polar has rank two. The base has private terms $x_i y_i$, so independence persists, and adding a row cannot enlarge the common radical. The zero-size tautology can be padded by one unused variable. These are many-one reductions with polynomial-time checking of proposed assignments. For the version supplying a right inverse, the affine identity can also be verified by coefficient comparison.

For signed sources the base rows have individual polar rank at most four, since the added term in any row is at most one product of two affine bits plus an affine term. Even a degree-two test can therefore turn a map whose entire image is easy to invert into a stable core encoding arbitrary SAT. This does **not** prove hardness for the earlier [one-unmatched-affine-clause problem](FIXED-BLOCK-PLAN.md). The rank-four residuals need not be single affine clauses, and the additional pin here constrains the **input** to a map, not a further choice of its target.

### A complete family of easily invertible regions

The same reduction gives an explicit family of $2^n$ coordinate flats of dimension $m$, indexed by labels $a\in\mathbb F_2^n$. On **each** flat the base map is bijective onto the entire output space. It has a polynomial-time inverse there. For output zero, exactly the labels solving the source give a preimage with the prescribed bit zero.

To construct a flat, form the $2n$ bits $(a,\mathbf1+a)$. For each data pair fix its first member to one if the corresponding bit is one, and otherwise fix its partner to one. For every control and leaf fix its partner to one. Exactly one member of each pair remains free. Given an arbitrary output, the data rows first determine their free bits. This determines all tests. The leaf rows now give the leaves. Read the last control from its output and determine the remaining controls in reverse order. This triangular inversion is unique and uses one evaluation of the source map plus a linear number of bit operations in the circuit model. The explicit bit-mask implementation also has polynomial cost. The inverse on a flat need not be affine.

At output zero the data bits equal $(a,\mathbf1+a)$, the leaves equal the test values, and $c_d=0$. The recurrence $c_i=c_{i+1}\lor l_i$ makes the requested bit exactly the OR of the failed source tests. Thus one label succeeds per source model, including the unique gate completion for a signed formula. These flats can overlap. The theorem concerns coverage of the required witness query and makes no claim that their union covers all base preimages. [Implementation of the inverse](paired_section.py) in `chart_word` is checked for all labels and targets in the small enumeration.

**Implication for the next step.** A witness that hits every target once can lose all solutions for an additional prescribed test. A universal extension that decides arbitrary pins on these paired maps and lifts a witness would suffice for unrestricted SAT. Removing the controls alone can make the representation smaller while leaving the full decision problem intact. Any proposed second section or adaptive family should be tested against this reduction and charged for how it finds an eligible section. The reduction establishes no superpolynomial lower bound for SAT.

## 6. Checks and scope

The [Lean module](PairedSection.lean) checks the mixed-minor vanishing theorem under the cleaned column hypotheses, the invertible leading-block extension, simultaneous translation of the increments given independent observations in surjective form, and the two control-chain equivalences for arbitrary test values. The remaining coordinate reductions, higher-degree construction, counts, complexity bounds and the full compiler correspondence are written arguments. The code is tested separately.

The [suite](check_paired_section.py) tries all 65,536 four-by-four binary matrices, evaluates every target on 24 disguised systems, and checks every returned section on another 160 maps without the promise. A 24-input, 12-output positive control raises the rank of the origin-based greedy construction from seven to a section of rank twelve by using a translated space. This is distinct from both the cyclic example and the dense 24-input, 18-output benchmark. The tests compare derivative subspaces with enumeration on 100 random maps, verify hidden examples of degrees three to five, enumerate every word in both reductions for 14 small cases, and check five signed formulas. Run `python research/check_paired_section.py` or the complete `python verify.py --report verification.json`.

**Attribution.** This is AI-assisted work in the intersection-certificates project. The method combines established ideas including [bilinear variable splitting in multivariate polynomials](https://archive.ymsc.tsinghua.edu.cn/pacm_download/672/12617-dingjt-p1.pdf), [simultaneous diagonalization for tensor decompositions](https://tensorlab.cms.caltech.edu/users/anima/pubs/tensorbook.pdf), our earlier [Pfaffian linearization](PFAFFIAN-SLICES.md) and [translated section method](QUADRATIC-WITNESSES.md). The mixed terms here are restricted to a diagonal pairing in hidden coordinates. The proof makes essential use of that restriction. We propose the full recovery guarantee and its one-bit boundary for review. Historical priority has not been established.
