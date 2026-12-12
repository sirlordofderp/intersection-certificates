# A small reusable family of genuine common bases

**Theorem (written proof).** Given two column representations on $n$ elements over the same field, one can deterministically construct a family of at most
$$
          1+r+\left\lfloor (r/2)\log_2 r\right\rfloor
$$
**actual common bases**, where $r\le n$ is the rational dimension of the span of all common-basis differences. Take the logarithmic term as zero at $r=0$. If there is no common basis the output is empty. Simultaneously for every abelian group, every labeling of the ground set and every single forbidden sum, a common basis avoiding that sum exists if and only if the family contains one. No group or labeling is needed to construct the family. In fact the family generates the full integer difference lattice.

For example, once the matrices have been processed, a user can color any elements red and ask for a common basis with an odd or even red count, just by scanning this list. A request for a particular multi-bit value is different. A group homomorphism can vanish on a linear combination without vanishing on any single representative.

[Implementation](principal_lattice.py) · [Proof of the integer generator algorithm](PRINCIPAL-LATTICE.md) · [Replay](check_principal_lattice.py) · [Results](principal-lattice-experiments.json)

## Why this needs another step

Computing generators of an integer lattice need not give actual members of the original family. Even a maximal rationally independent list of genuine members may be insufficient. Over $\mathbb F_3$ the three-by-three matrix with zeros on the diagonal and ones elsewhere has exactly the three pairs and the triple as nonempty nonsingular principal sets. The pairs span over $\mathbb Q$ but have even coordinate sum as an integer lattice. The triple is needed as well. Over $\mathbb F_2$ the triple is singular. The replay checks both cases.

## Proof and construction

Normalize the representations at one common basis $B$ and form the [exchange matrix](PRINCIPAL-LATTICE.md#3-from-principal-sets-to-common-bases). It suffices to extract genuine nonsingular principal sets whose indicators generate $\Lambda(M)$, since the fixed coordinate sign change sends their indicators to common-basis differences. Add $B$ itself to the recovered family.

**Separation by deletion.** For any current subgroup $J$ of the integer vectors with a membership test, we can detect whether some feasible indicator lies outside $J$. Compute [integer generators](PRINCIPAL-LATTICE.md) and check membership of each. The whole lattice lies inside $J$ exactly when all generators do. If the test detects an escape, delete each available vertex whenever an escape still exists in the principal restriction, always extending by zeros to the original coordinates. Existence of a feasible subset outside a fixed $J$ is monotone in the available vertices. Thus the remaining set itself is feasible and outside $J$. Each extraction uses at most $n+1$ generator calls.

**First phase.** Use the rational span of the indicators found so far, intersected with $\mathbb Z^n$, for $J$. Extract until it contains the entire lattice. This takes $r$ successful extractions. Pick $r$ independent columns of the resulting $r$ by $n$ array. Projection onto these columns is injective on the entire rational span. The projected genuine vectors generate a full-rank sublattice of $\mathbb Z^r$ of index $\Delta$, the absolute determinant of the pivot minor. It satisfies $1\le\Delta\le r^{r/2}$ by Hadamard. Stop immediately at rank zero or index one.

**Second phase.** Use membership of the projection in the current projected integer lattice for $J$. Each new genuine vector strictly enlarges it, reducing its index by a factor of at least two. Consequently at most $\lfloor\log_2\Delta\rfloor$ further vectors are needed. Once no escape exists, equality after projection implies equality before projection by injectivity. Applying the exchange correspondence proves the size claim.

If every retained common basis has sum $b$, every retained difference has sum zero. The same is true on the integer lattice they generate, so all common bases have sum $b$. This gives the simultaneous avoidance guarantee. In particular, if the desired value is one of two possible labels, exclude the other.

## Bit cost, including lattice membership

General polynomial-time integer normal form methods are available from [Kannan and Bachem](https://doi.org/10.1137/0208040). Here a fixed determinant supplies a direct size bound. The implementation uses exact reduced rational arithmetic in phase one. With only zero-one rows inserted, pivot entries and reduced coefficients are ratios of minors, by elimination or Cramer's rule. Their bit sizes are $O(n\log(n+2))$. The tested generator coordinates also have polynomial bit size as proved in the [lattice note](PRINCIPAL-LATTICE.md#4-full-cost-and-scope). Sums of $O(n)$ such fractions still have polynomial-size numerators and denominators.

In phase two start with the upper triangular rows of $\Delta I$ and insert the projected genuine vectors. This does not change the intended initial lattice, which contains $\Delta\mathbb Z^r$ by the adjugate identity. When inserting a row with first remaining entry $b$ against a positive pivot $a$, take $pa+qb=g=\gcd(a,b)$. Replace the two rows by the unimodular combination with rows $(p,q)$ and $(-b/g,a/g)$. The pivot becomes $g$ and the new row has zero there. Reduce later coordinates modulo $\Delta$ at each step. This preserves the lattice because every $\Delta e_j$ for a later coordinate already belongs to the unchanged tail rows. Indeed in an invertible triangular basis the coefficients on earlier pivots of a vector vanishing there must be zero. At the end the surplus row is zero. Membership uses the same triangular elimination, rejecting a nondivisible pivot and reducing the tail modulo $\Delta$.

For the finite-field bit model in the lattice note let $N$ be the explicit input length plus two. There are $O(N^2)$ extractions and $O(N^3)$ generator calls including unsuccessful attempts. Each call costs at most $O(N^{25})$ bit operations by that note. There are $O(N^3)$ generators per call. For each membership test even $O(N^4)$ scalar operations on $O(N^3)$-bit operands, with schoolbook arithmetic, Euclidean reduction and linear scans of the working arrays, fit within $O(N^{25})$ bit operations. Index updates use smaller operands. A loose bound for the full construction, including recovery and checking the principal sets, is $O(N^{40})$ bit operations and polynomial space. The bound concerns compilation of this family. A single avoidance query can use the earlier direct bound.

## Replay and limits

**Rank-one switches.** At an invertible binary setting $x$, apply `actual_generators` to the transfer matrix from [the switch theorem](PRINCIPAL-PARITY.md#4-rank-one-switches-and-common-bases). Keep $x$ and toggle each returned set from $x$. Every setting in this list is nonsingular. Its differences generate all integer differences of nonsingular settings, since toggling an index $i$ contributes the fixed sign $1-2x_i$ in that coordinate. Thus one can precompute actual switch choices for all parity queries as well.

Use `actual_generators(matrix, field)` for principal sets or `representative_bases(left, right, n, field)` for two matrices given by rows. For example, the two rank-one rows below have three common bases, each a singleton.

```python
from principal_lattice import representative_bases

bases = representative_bases([[1, 1, 1]], [[1, 1, 1]], 3, field=2)
assert {tuple(b) for b in bases} == {(0,), (1,), (2,)}
```

Run the example in `research`. The [suite](check_principal_lattice.py) uses independent cofactor expansions and integer Hermite forms. It checks the lattice generated by returned principal sets against all actual sets on 1,800 seeded instances, and that of returned common-basis differences against all common-basis differences on 2,500 trials. The small finite fields have orders 2, 3, 4, 5 and 7.

This is a written corollary of the proposed integer lattice theorem. The extraction, index argument and program have no end-to-end Lean formalization. The unproved unrestricted SAT goal would require a new idea for [joint equality of many discrepancy bits](AFFINE-SECTION-SAT.md#3-one-forbidden-group-label-versus-one-required-label). The representative family above preserves every test of avoiding a single value. It can omit a basis hitting a particular value.

**A concrete missed SAT witness.** Consider $(x\lor y)\land(x\lor\neg y)\land(\neg x\lor y)$. The only consistent word sets all six occurrences to one. With the column pairs in occurrence order, the actual family misses it. This example is reproducible in `research`.

```python
from parity_sections import compile_two
from principal_lattice import representative_bases

formula = [(1, 2), (1, -2), (-1, 2)]
_, _, (M, _) = compile_two(formula)
I = [[int(i == j) for j in range(6) for b in (0, 1)] for i in range(6)]
B = [[((M[i] >> j) & 1) ^ int(i == j and b)
      for j in range(6) for b in (0, 1)] for i in range(6)]
words = [sum((e % 2) << (e // 2) for e in basis)
         for basis in representative_bases(I, B, 12)]
assert words == [2, 34, 50, 6, 14, 3, 1]
assert 63 not in words
```

The full signed solver is separate and returns $x=y=1$. The example refutes scanning only this family for an exact vector hit.
