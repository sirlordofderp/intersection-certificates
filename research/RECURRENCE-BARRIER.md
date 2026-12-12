# How a 91-variable formula separates two detector representations

[Transfer proof](RECURRENCE-TRANSFER.md) · [Replay](check_recurrence.py) · [Results](recurrence-experiments.json) · [Original benchmark](check_switched_pencil.py) · [Finite search in Lean](LocalHit.lean) · [Open question](DENSITY-DECODERS.md)

**Result for review.** On the 91-variable example below, a recurring rational nonzero detector in the original prime-residue coordinates must have order greater than $2^{278}$. The bound survives any bijective relabeling of the 91-bit cube. After a particular many-to-one decoding from 13 bits, a constant sequence of order one suffices. These are orders of different sequences on different parameter spaces. They do not measure elapsed time or a speedup.

## Which detectors are covered?

Use distinct odd primes $p_i$ and decode each coordinate by a surjective bit-valued function of time modulo its own prime. A homogeneous rational linear recurrence with constant coefficients must be nonzero infinitely often. Beyond a finite prefix each nonzero term must decode to a model. The detector need only witness some models. It can be nonperiodic.

The [written transfer theorem](RECURRENCE-TRANSFER.md) gives a nonzero multilinear polynomial supported on models with every monomial $S$ satisfying $\prod_{i\in S}(p_i-1)\le r^2$, where $r$ is the order. For a maximum-degree monomial, every fixing outside its coordinates preserves its coefficient. Hence if there are $m>0$ models on $n$ bits, its degree is at least $d=n-\lfloor\log_2 m\rfloor$. With $q_i$ the odd primes in increasing order,

$$
r^2\ \ge\ \prod_{i=1}^d (q_i-1).
$$

Only the model count enters this inequality. This proves invariance of the lower bound under bijections, including invertible affine changes of variables. It makes no claim about zero detection, sign detection, arbitrary state machines, or unrestricted SAT algorithms.

## Exact example

Start with 13 free bits, forbidding every consecutive run of three ones. In lexicographic pair order append the OR of each pair of distinct base bits, complementing the first output. Four clauses per pair exclude the four wrong triples. There are 78 forced outputs, 91 variables and $11+4\cdot78=323$ clauses. Each accepted base word has exactly one extension.

Let $a_b$ count allowed length-$b$ base words. Splitting by the final run of ones gives $a_0=1$, $a_1=2$, $a_2=4$ and $a_b=a_{b-1}+a_{b-2}+a_{b-3}$ for $b\ge3$. Thus $a_{13}=3136$ and $d=91-11=80$. The product of the first 80 odd-prime prices exceeds $2^{556}$. The [exact integer replay](check_recurrence.py) checks the product, square root and model count. It enumerates 8,192 base words, feeds their unique extensions through the signed clauses and compares the accepted set with the decoder image.

**Decoder.** Read arbitrary base bits from left to right. Copy each bit except when the preceding two output bits are both one, in which case output zero. Then append the forced pair values. This avoids 111 and fixes every base word already avoiding 111. The image therefore equals the full model set. Every parameter is valid, so the sequence $u(t)=1$ works on the parameter cube. The decoder still performs the work of building the assignment.

This argument works for each base length $b\ge3$. There are at most $2^b$ models, so $d\ge\binom b2$ in the original coordinates. Since $q_i-1\ge 2i$, $r^2\ge 2^d d!$. In contrast the decoder takes $O(b^2)$ Boolean gates. A straightforward bit implementation can scan the input for each pair and the output for each clause, within $O((b+2)^6)$ operations including verification. The [earlier fibre projection](FIBRE-PROJECTION.md) already recovers a model of the 91-variable instance.

## A second obstruction with many solutions

For $k$ disjoint positive triples there are $7^k$ models. A maximum-degree monomial of the transfer polynomial must touch every triple. Otherwise fixing the missed triple to zero preserves that monomial while excluding every model. Therefore $d_{\rm polynomial}\ge k$, giving $r^2\ge 2^k k!$ even here. With the first $3k$ odd primes the ordinary number of false clauses has polynomial recurrence order, but it is **zero** on models. The change of signal matters.

**Verification scope.** The order lower bound uses written mathematics and exact integer calculations. LocalHit verifies the finite extraction and counting argument given local functions. It does not formalize the spectral transfer, the model density inequality or the decoder. No general solver lower bound follows.
