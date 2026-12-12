# Reading an encoded witness without finding its seed

[Lean core](CodedTransport.lean) · [Algorithm](coded_transport.py) · [Replay](check_coded_transport.py) · [Results](coded-transport-experiments.json) · [Limitation](TRANSPORT-BARRIER.md)

Suppose a circuit predicts an error-correcting encoding of a satisfying assignment on certain unknown inputs. We can sometimes recover **every distinct assignment on those inputs** by reading just one word per setting of a few influential bits. The reader never has to find an input where the prediction is exactly right. The assumptions on where it is right matter.

## The finite theorem

Fix some seed bits, called heavy, and identify each setting of the remaining bits with its set $X$ of ones. A subset of these settings is called visible. Each visible setting has a label, for example the assignment encoded there. For an integer $t\ge 0$ assume the following in every heavy setting.

1. **Hitting intervals.** For every visible $X$ and every $A\subseteq X$ there is a visible $Y$ with $A\subseteq Y\subseteq X$ and $|Y\setminus A|\le t$.
2. **Agreement.** Comparable visible settings differing in at most $t+1$ positions have equal labels.

Then every visible $X$ has a visible subset of size at most $t$ with the same label. In particular, if a single reader at the all-zero light setting returns the right label for every visible setting of weight at most $t$, it returns the right label for every visible setting in the slice.

**Proof.** Take a smallest visible subset of $X$ carrying its label. If its size exceeds $t$, remove $t+1$ positions to form $A$. Hitting the interval from $A$ to the chosen subset produces a strictly smaller visible subset. It differs in at most $t+1$ positions, so agreement preserves the label. This contradicts minimality. The reader claim follows by applying its guarantee to the small representative. The minimum is used only in the proof.

**Where the first hypothesis comes from.** The following types of visible sets can be freely united. Use any member containing the upper endpoint.

- The support of a sum over a field, each summand depending on at most $t$ bits. Fix the positions in $A$ to one and those outside $X$ to zero. The [local extraction lemma](LocalHit.lean) gives a nonzero evaluation supported on the remaining positions of one summand. This covers degree-at-most-$t$ multilinear polynomials. The number of different sums is immaterial.
- A binary affine coset of codimension at most $t$. Starting at $A$, the required syndrome change is in the span of the columns indexed by $X\setminus A$, since $X$ works. Use a basis of at most $t$ of these columns. This also handles an arbitrary acceptance predicate on at most $t$ independent parity observations.
- Over the binary field, intersecting a degree-$d$ nonzero test with $k$ affine equations costs at most $d+k$ in this parameter. Multiply by the product of the $k$ equation indicators.

The union must consist entirely of true successes. It may omit other successes. No search for a sum or a coset is part of the reader.

**Why one extra position matters.** Take $n=t+1$ bits and just the two antipodes as visible, with distinct labels. Their indicator support is obtained over any field from
$\prod_i(1-x_i)-(-1)^n\prod_i x_i$, of degree at most $t$ by cancellation. It is also described by $t$ adjacent equalities. Agreement up to $t$ changes holds vacuously for distinct points. The all-ones label has no representative of weight at most $t$. This shows the need for the extra position in the abstract shrinking argument.

## One concrete reader

Let $F$ be a signed CNF on $b\ge1$ bits. Let $G$ be a supplied Boolean circuit on seed bits, with $N$ designated output bits. On visible seeds require $G(s)=C(x)$ for a model $x$ of $F$. Use $x$ as the label. For each seed coordinate $i$ let $c_i$ bound how many output positions can change on **any** flip of that bit. The number of outputs reachable from that input in the circuit is a safe upper bound. Put $W=\sum_i c_i$.

Take the least prime $p\ge\max(5,2b+1)$ and the least power of two $w>p$. Set $N=pw$. Encode the $b$ message bits as the low-to-high coefficients of a polynomial $f$ over $\mathbb F_p$. For every field element $a$, write $y=f(a)$ as its standard binary representative. Output a block of $w$ bits $\langle y,j\rangle\bmod 2$ for $0\le j<w$, using binary inner products. Distinct inner words disagree on half the positions. Two different polynomials agree at most $b-1$ times. Hence the minimum distance is at least $(p-b+1)w/2>N/4$.

Put $\rho=\lfloor N/16\rfloor$, $u=\max(1,t)$ and
$$
B=\{i:uc_i>\rho\},\qquad h=|B|\le uW/(\rho+1)\le 16uW/N.
$$
Fix the bits in $B$. Changing up to $t+1$ remaining bits changes at most $2\rho$ outputs by the triangle inequality, so two visible endpoints must agree. Changing at most $t$ such bits changes at most $\rho$ outputs. Thus bounded-distance decoding of the prediction with every light bit zero meets the reader hypothesis. The interval condition is needed on each such slice and follows from the families above by restriction.

**Algorithm.** Enumerate the $2^h$ heavy settings. For each, read the prediction once at that centre, decode within radius $\rho$, and keep a message only after checking every original signed clause. Return the distinct checked candidates. Every visible label occurs on the list. Extra checked models are harmless. If the heavy budget is exceeded, decline. An empty result is inconclusive unless a separate theorem guarantees visibility on every satisfiable input and the budget is respected.

**Decoding proof.** Round each block to a nearest inner word, resolving ties deterministically. Each erroneous symbol costs at least $w/4$ bit errors, so at most $e=\lfloor p/4\rfloor$ symbols can be wrong. For rounded symbols $y_a$, solve the linear equations
$$Q(a)=y_a E(a),\qquad \deg Q<b+e,\quad E\text{ monic of degree }e.$$
On a word in range, take the product of linear factors at erroneous positions, pad to degree $e$, and use $Q=fE$. For any solution, $Q-fE$ has at least $p-e\ge b+e$ roots and degree below $b+e$, so division recovers $f$. Reject inconsistencies, remainders, nonbinary coefficients and re-encodings outside the radius. This uses classical [concatenated codes](https://www.cs.cmu.edu/~venkatg/pubs/papers/frozen.pdf#page=167) and [Welch–Berlekamp decoding](https://www.cs.cmu.edu/~15853-f19/scribes/lec5.pdf).

**Cost.** Let $L$ now count the entire explicit input, including message and seed positions, circuit, formula and parameters. Put $H=L+2$. Bertrand's bound gives $p,w=O(H)$ and $N=O(H^2)$. Trial division suffices for choosing $p$. Traversing the circuit per seed bounds all impacts. The reader uses one circuit evaluation, $O(p^2w)$ inner bit comparisons, $O(p^3)$ field operations on $O(\log H)$-bit residues, polynomial division, re-encoding and a clause scan per centre. Intermediate sums can be reduced after each operation. Explicit bit arrays, schoolbook arithmetic and even linear scans for circuit wires fit comfortably within $O(H^{20})$ bit operations per centre. A binary trie for messages costs $O(b)$ steps per insertion with addresses of $O(H)$ bits, and suffices for ordered output. This gives a loose deterministic bound $O((2^h+1)H^{20})$ in bit operations and at most that much space. This bound describes the explicit algorithm. The Python reference accepts a prediction callback and uses a set for deduplication. The caller must account for that callback and supply safe impacts.

A cap $h\le c\log_2 H$ for fixed $c$ gives a polynomial bounded attempt. In particular this works when $uW/N=O(\log H)$. The cap can fail when $h$ grows linearly. For a SAT bound in the **original** length, constructing the circuit and ensuring visibility and budget on yes inputs must also be done in polynomial total time, including unsuccessful proposals. That construction remains open.

## A tolerance for imperfect predictions

The same proof works if a visible prediction is within $\eta$ bits of its labelled word, where $0\le\eta\le\rho$. Use $B=\{i:uc_i>\rho-\eta\}$ instead. Two nearby visible labels have codewords at distance at most $2\eta+2(\rho-\eta)=2\rho$, so they agree. A small representative puts the centre within $\eta+(\rho-\eta)=\rho$ of its word. Now $h\le uW/(\rho-\eta+1)$. The reference implementation chooses the threshold for $\eta=0$. This extension is a written argument only.

## Evidence and scope

Lean checks the local-sum implication, shrinking and conditional recovery in **CodedTransport.from_sums**, **shrink** and **recover**. The coset proof, coding specialization, decoder analysis and complexity bounds are written arguments. The implementation is tested separately.

The replay computes the least interval radius and checks the deletion step on all 65,535 nonempty supports on four bits. It checks antipodes in dimensions 2 through 9 and compares 1,530 decoding trials against exhaustive bounded-distance search for message lengths 1 through 8. One deliberately constructed predictor has four built-in messages, two heavy bits and 34 light bits. In each slice only the all-ones light setting gives the exact codeword. Four centre reads recover the two messages passing the signed formula, 23 and 53, without scanning the $2^{34}$ light settings per slice. This tests recovery given a predictor. The replay also includes a satisfiable miss and a budget refusal.

See the [coverage obstruction](TRANSPORT-BARRIER.md) for why requiring the predictor to retain every solution can be too strong.
