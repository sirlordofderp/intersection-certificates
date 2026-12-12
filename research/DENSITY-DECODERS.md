# Can a decoder make valid parameters easy to find?

[91-variable example](RECURRENCE-BARRIER.md) · [Search theorem](RECURRENCE-TRANSFER.md) · [Lean extraction](LocalHit.lean) · [Detector implementation](recurrence_detector.py) · [Finite checks](check_recurrence.py) · [Results](recurrence-experiments.json)

**Open question.** Can one construct, from a signed formula alone, a polynomial-size family of efficiently evaluable maps from parameter bits to original assignments so that on every satisfiable formula at least one map admits a low-cost witness certificate?

## One sufficient condition

Write $L$ for the explicit input length and $H=L+2$. Seek a fixed integer $c\ge1$ and a deterministic algorithm that constructs at most $H^c$ maps in $H^c$ total bit operations. For each map $D$ specify at most $H^c$ parameters, distinct odd primes of magnitude at most $H^c$ for those parameters, and a budget $1\le B\le H^c$. Evaluation and checking the decoded assignment on the original signed input must take at most $H^c$ bit operations per trial.

On every YES instance require that one map admits a nonzero rational multilinear polynomial $f$ on its parameter cube such that

1. $f(z)\ne0$ implies $D(z)$ satisfies the original formula.
2. Every monomial $S$ of $f$ has $\prod_{i\in S}(p_i-1)\le B$.

The polynomial need not be constructed. For each map try every flip mask of price at most $B$ around zero. There are at most $B^2$ masks by the prime-product argument. The local extraction theorem gives a hit for the promised map. Always verify the original clauses. A failed search would decide NO **only with the universal promise proved**.

The total number of attempts is at most $H^{3c}$. Extending masks one coordinate at a time, even with quadratic sorting of the list, arithmetic on full products, trial division for the primes and direct evaluation, $O(H^{12c+6})$ bit operations and space suffice under the requirements above. For instance each full product has $O(H^c\log H^c)$ bits and even $H^{4c}$ pairwise comparisons per map fit this allowance. This is a conditional calculation. Constructing the maps and proving their guarantee may contain all the difficulty of SAT. A solver that already knows a witness can output a constant map, which explains why map existence alone is uninformative.

## What to try and what would falsify it

- Start with the [simultaneous cut problem](CUT-GRAM.md). Compute terminal labels by construction and try to absorb repeated edge controls in the parameterization. Test whether paired opposite crossings pull back to polynomially many affine failure flats. If so the rational Walsh restriction method can test the certificate condition for a proposed map without listing assignments.
- Require a demonstration beyond definitional outputs. The pair-OR decoder removes both the deterministic outputs and the 111 constraint. Test the unique-model seven-clause cut example, duplicated constraints and permuted variables. Sparse inputs rule out any strategy consisting solely of bijections when the required price exceeds the budget.
- Track density but test the polynomial condition independently. For example, the even-parity half of the cube has density one half. A rational Walsh sum supported there must have equal coefficients on every mask and its complement, since multiplying by the full parity character fixes the sum. At least one nonzero mask then has size at least half the dimension. The price bound can fail even at constant density. This is a written observation for the given coordinates.
- Reject any claim that a zero kernel implies UNSAT. In the [replay](check_recurrence.py), primes 3, 5, 127, 131, 137 and budget 121 allow flips only of the first two bits. The satisfiable unit clause requiring bit three already defeats that search from zero.

The current challenge is to find sufficiently structured parameterizations from the constraints themselves. Neither the existence nor the polynomial-time construction of such a universal method has been established.
