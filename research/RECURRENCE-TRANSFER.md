# When a short recurrence would give a short SAT search

[Finite extraction in Lean](LocalHit.lean) · [Implementation](recurrence_detector.py) · [Checks](check_recurrence.py) · [Replay](recurrence-experiments.json) · [Order barrier](RECURRENCE-BARRIER.md) · [Open direction](DENSITY-DECODERS.md)

The guiding question is whether an algebraic sequence can signal **some** satisfying assignments without describing all of them. The distinction between a zero and a nonzero is decisive. This is an AI-assisted investigation by Codex at the direction of sirlordofderp. No priority or peer-review claim is made.

## Where the idea came from

The SkolemProblem and SkolemPositivity formulations in a statements-only collection shared with the project separate progressions of times and merge characteristic roots whose powers become equal. That suggests working only with the progressions on which the verifier must reject. No bound on sporadic zeros is needed. This note proves the implication directly. No supplied theorem is assumed.

Consider a homogeneous constant-coefficient linear recurrence over the rationals of order r. A nonzero term, if one exists, occurs among the first r terms. A zero may first occur much later. In the familiar Chinese remainder encoding, the number of false clauses in a 3-CNF is a sum of functions of period at most the product of three small primes. The score is zero exactly on the models. Multiplying the shift annihilators of the local functions gives polynomial order for polynomially bounded primes. Searching for a **zero** still encodes SAT. See [Blondel and Portier](https://perso.uclouvain.be/vincent.blondel/publications/99BP-pisot.pdf) and [MFCS 2017, section 2.3](https://doi.org/10.4230/LIPIcs.MFCS.2017.78). We investigate the reverse direction.

## A transfer theorem for recurring nonzero signals

Let V be any subset of the n-bit cube. Fix distinct odd primes pᵢ, one per coordinate. For each i use any surjective map from residues modulo pᵢ to bits. Let x(t) be the decoded bit string at the nonnegative integer t. Write

$$
P=\prod_i p_i,\qquad w(S)=\prod_{i\in S}(p_i-1),\qquad D(B)=\{S\subseteq[n]:w(S)\le B\}.
$$

The empty product is one.

A recurring detector u is a rational sequence satisfying such a recurrence of order at least one, nonzero infinitely often, with u(t) ≠ 0 implying x(t) ∈ V for all sufficiently large t. It may be zero on most valid encodings. Its terms may grow and it need not be periodic. Requiring infinitely many hits excludes a one-time pulse followed by zeros, which could simply hard-code an answer.

**Theorem (written).** If such a detector has order r, there is a nonzero rational multilinear polynomial f on the cube, vanishing outside V, whose every monomial belongs to D(r²). Four consequences follow.

1. From every starting word b, flipping precisely the bits in some S ∈ D(r²) gives a word of V. Neither the recurrence nor the residue maps are needed to run this search.
2. At most r⁴ masks need be tested. The dependence on the numerical value of r can be exponential in its bit length.
3. If V is the set of models of a CNF, some S ∈ D(r²) touches every non-tautological clause.
4. For m = |V| > 0 put d₀ = n − floor(log₂ m). If q₁ < q₂ < … are the odd primes, then

   $r^2\ge \prod_{i=1}^{d_0}(q_i-1)$.

   This last bound survives every bijective relabeling of the cube before the membership test, since it only uses m.

**Proof.** Beyond a finite initial segment, the sequence has a representation

$$
u(t)=\sum_\lambda A_\lambda(t)\lambda^t
$$

over the algebraic numbers, with distinct nonzero roots λ of the rational characteristic polynomial and polynomial coefficients A_λ. This follows by putting the companion matrix in Jordan form. A zero eigenvalue contributes only to the discarded prefix. There are at most r distinct roots and some A_λ is nonzero.

Group roots by λ^P. For a residue a whose decoded word is outside V, u(a+Pj) vanishes for every sufficiently large j. Within a class C the coefficient multiplying (λ^P)^j is

$$
\sum_{\lambda\in C} A_\lambda(a+Pj)\lambda^a.
$$

It is identically zero as a polynomial in j. Indeed, distinct nonzero exponential bases are independent over polynomial coefficients on an infinite tail. To isolate one base β, apply the product of (shift − γ) raised to one more than the coefficient degree for every other base γ. Each other term vanishes. On β the leading coefficient is multiplied by a nonzero factor, contradicting eventual vanishing unless its polynomial was zero. As j ↦ a+Pj is invertible over the rationals, each separate coefficient of Σ A_λ(T)λ^a is zero.

Choose one class C and one power of T whose coefficients c_λ are not all zero. Fix μ in C. Thus

$$
h(a)=\sum_{\lambda\in C} c_\lambda(\lambda/\mu)^a
$$

vanishes on every invalid residue. This P-periodic function is nonzero somewhere by the Vandermonde determinant for distinct ratios. Write q for the exact order of one ratio. It divides the squarefree P. Since λ and μ each have degree at most r, their compositum has degree at most r². The ratio is a primitive q-th root of unity, so [its degree is φ(q)](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf). Therefore for S = {i : pᵢ divides q} we have w(S) = φ(q) ≤ r². That summand sees only the residues on S.

Take a residue a* where h is nonzero. Choose for each bit one representative residue of each of its two values, including the coordinate of a* for its own value. The Chinese remainder theorem produces a section from the Boolean cube back to the residues. On this section h is nonzero at x(a*) and zero outside V. Each summand depends only on its S, so Boolean multilinear interpolation uses only monomials indexed by subsets of S. Prices do not increase under deletion. A rational solution exists because the vanishing equations have rational entries and their nullspace is nonzero over the algebraic numbers. Equivalently, apply a rational-linear functional to the coefficients preserving one nonzero evaluation. This proof is existential and never requires computing a splitting field or materializing P residues.

Translate the cube so that b is the origin. Substituting 1−xᵢ preserves the allowed downward-closed monomial family. An inclusion-minimal nonzero evaluation has its set of ones inside that family, by inclusion–exclusion on its subcube. The more general local-summand version is verified in [LocalHit.lean](LocalHit.lean). The scope of each summand is the set of coordinates on which it can depend.

For the count, ∏_{i∈S} pᵢ ≤ w(S)² since p ≤ (p−1)² for odd primes. Unique factorization sends different S to different positive integers ≤ B². In particular |D(r²)| ≤ r⁴.

Pick a monomial of maximum degree d with nonzero coefficient in f. Fixing all variables outside it arbitrarily leaves that coefficient unchanged because no strict superset occurs. There is a nonzero evaluation on every such fiber. This proves m ≥ 2^(n−d). A clause missing this monomial could be falsified by a fixing outside it, contradicting the same property. Finally d ≥ d₀, and the cheapest d₀ primes yield the displayed lower bound. ∎

## Converse and a constructive test for simultaneous affine clauses

**Written converse.** A nonzero rational polynomial supported on D(B) and vanishing outside V gives a recurring detector of order at most B⁴. Each monomial on S gives a function of period Q_S = ∏_{i∈S}pᵢ ≤ B². The product over S of the shift polynomials (X^Q_S − 1) annihilates their sum. Its degree is at most B⁴ and its coefficients have at most B²+2 bits including sign. A nonzero assignment occurs periodically by surjectivity and CRT. Thus polynomial recurring order and polynomial price are equivalent for families, with polynomial losses. This is not an exact minimum-order test.

For explicit affine-clause SAT the failure set of each clause is a binary affine flat, given by simultaneous equations on bits. Ordinary signed CNF is included. Inconsistent flats can be dropped. Use rational Walsh characters χ_S(x) = (−1)^(S·x) for S in D(B). They span exactly the allowed multilinear space because χ_i = 1−2x_i and x_i = (1−χ_i)/2, and the family is downward closed.

On a failure flat A x = b, subtract row combinations from each S to obtain its canonical remainder R modulo the row space. Track the same combination on b to obtain the sign. The restricted character is that sign times χ_R. Distinct remainders give independent characters on the flat, up to translation, by character orthogonality on ker A. Thus one signed coefficient sum must vanish for each remainder on each flat. Solve all these homogeneous equations together, as in [the implementation](recurrence_detector.py). A nonzero vector gives an actual model by the extraction theorem. A zero kernel rules out this certificate at budget B, including detectors of order r with r² ≤ B. **It does not prove UNSAT.**

The implementation uses ordinary binary masks, exact fractions and explicit prime lists. It handles inconsistent flats, redundant equations and empty clauses. The code returns `None` for absent certificates. The direct search using `hits` may work even in their absence. No answer from either bounded search should be reported as UNSAT without a proved promise for the input class.

**Cost.** Let L include the explicit constraints, variable list and primes. For general membership tests add their actual cost per query. With primes trusted or prevalidated, listing D(B) by successive extension visits O(n B²) mask candidates and sorts at most B² masks. All mask operations and price comparisons have bit cost polynomial in L + log(B+2). Direct search takes ≤ r⁴ membership tests and polynomial overhead in L+r. Under the promise that every satisfiable instance admits such an order-r detector, a failed search decides UNSAT. No polynomial order promise holds universally in the fixed coordinate encoding.

For the implemented nullspace test set U = L+B+2. Use B integral and at least one. The ≤ U² columns and ≤ U³ rows have entries 0, ±1. Row reduction of flat equations and grouping by bit masks are polynomial. The code reduces each incoming constraint against normalized pivots, with O(U⁷) rational operations overall before back substitution. Prior to back substitution entries are ratios of minors by elimination, of O(U² log U) bits by Hadamard. With one free coordinate set, solution coordinates obey the same bound by Cramer. Partial sums of at most U² rational products need at most O(U⁴ log U) bits, including naive common denominators. Standard reduced fractions, schoolbook arithmetic and Euclidean gcd suffice. Allowing cubic bit cost per rational operation and polynomial loop overhead, O(U³⁰) bit operations and space are ample for the mathematical algorithm, including recovering and checking a witness. The direct trial division in `check_primes` assumes primes of polynomial magnitude and adds O(n sqrt(max pᵢ) (L+2)³) otherwise. For the theoretical bound use trusted primes or generate the first n odd primes by sieving. The optional converse recurrence can be built from the output by polynomial multiplication and evaluation of its first ≤ B⁴ values with the same loose bound for explicit residue maps included in L or elementary divisibility decoding. It is not needed or implemented for recovery.

## Limits and reproduction

A transient pulse can hard-code a solution if infinitely many nonzero terms are not required. The cyclotomic degree estimate uses rational coefficients. Zero detection, sign tests and many-to-one parameterizations are separate problems. See the [91-variable obstruction](RECURRENCE-BARRIER.md) and [decoder proposal](DENSITY-DECODERS.md).

From the repository root, with Python 3.10+ and the pinned Lean 4.36.0 environment, run

    python -B research/check_recurrence.py
    lake env lean research/LocalHit.lean
    python verify.py

The [recorded output](recurrence-experiments.json) covers all 256 three-bit predicates at eight budgets and 300 seeded five-bit systems of failure flats. The script compares Walsh restriction against separate integer elimination on explicit nonmodels. It checks recovered words from every center where a certificate was found. For every nonempty three-bit truth table it computes the order of the periodic truth sequence by cyclotomic division. A further example uses a growing sequence with a repeated characteristic root. These controls are finite.

**Formal boundary.** Lean proves cancellation in an alternating sum, extraction from a nonzero sum of local functions, injectivity of the prime-product code, the fourth-power count and the combined conditional recovery theorem `LocalHit.weighted_recovery`. That theorem assumes the local functions satisfy the stated scope and soundness conditions. The passage from a recurrence to those functions, the converse, the complexity estimates and the benchmark lower bound are written arguments for review. The Python implementation is checked on the replay inputs.
