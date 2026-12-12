# When preserving every model costs too much

[Recovery theorem](CODED-TRANSPORT.md) · [Lean core](CodedTransport.lean) · [Algorithm](coded_transport.py) · [Replay](check_coded_transport.py) · [Results](coded-transport-experiments.json)

A transformation that keeps every model can face a stricter requirement than a transformation that keeps satisfiability. The distinction survives arbitrary unions of simple tests.

## A count of distinct labels

Let $G$ predict $N$ output bits from any number of seed bits. On a visible set it must output words of a code with minimum distance $\Delta$. Labels are the messages. Each output bit depends on at most $\ell$ seed bits. Different outputs may use entirely different inputs.

Let visibility be any union of supports of sums of functions on at most $t$ coordinates per summand, or of binary affine cosets of codimension at most $t$, or a mixture. A visible point can have a certificate of its own. Each entire support or coset used must be sound.

**Claim.** With the explicit code in the [recovery theorem](CODED-TRANSPORT.md), at most $2^{16\ell\max(1,t)}$ different messages occur on visible seeds. For $M\ge1$ predictors with those bounds, covering all $2^b$ messages requires
$$ b\le \log_2 M+16\ell\max(1,t). $$

**Proof.** For each seed bit let $c_i$ count the output dependency sets containing it. Double counting gives $\sum_i c_i\le N\ell$. Fix the heavy bits of the recovery theorem. Its hypotheses hold after restriction. Every visible label in a slice must equal the same centre reading, hence there are at most $2^h$ labels. Apply the bound on $h$, then add over predictors. This counts labels even when the predictors and certificates have no efficient descriptions. In particular, adding more tests to the same predictor cannot defeat the estimate while keeping $t$ fixed.

**A version independent of the decoder.** For any code and any choice of heavy bits, suppose the sum of the largest $t+1$ remaining impacts (or all if fewer) is strictly below $\Delta$. There is at most one visible label per heavy setting. To see this, choose any visible seed in that slice as the new origin by complementing coordinates. The two certificate classes above are closed under these translations. Apply the shrinking theorem to any second visible seed. Its label occurs within $t$ flips of the new origin and therefore equals the first label. This argument uses the interval hypothesis after translation. An arbitrary rooted interval condition alone need not be translation invariant. The count needs neither an efficient decoding algorithm nor a method to find the new origin.

## Consequence for the earlier recurrence proposal

Suppose each predictor has any number of rational recurring detectors of order at most $r\ge 2$ in the [distinct odd prime encoding](RECURRENCE-TRANSFER.md). Require eventual soundness for the predictor. Count all labels at seeds hit infinitely often by at least one of these detectors. Then
$$
\#\text{labels}\le M r^{32\ell}.
$$
In particular, if all $2^b$ labels must recur and $\ell>0$, then $r\ge 2^{(b-\log_2 M)/(32\ell)}$. This applies even if different detectors target different models and use different primes.

There is a quantifier to check here. A single nonzero polynomial somewhere on the valid set would be insufficient. For each detector take $V$ to be the set of seeds it hits infinitely often. The cube is finite, so it eventually fires only in $V$. Fix any seed in $V$. Some residue $a$ modulo the product of the primes hits it infinitely often. In the progression expansion of the transfer proof, at least one grouped polynomial coefficient at $a$ must be nonzero, since otherwise the whole progression would eventually vanish. Use that coefficient, and choose bit representatives through $a$. This gives a sum nonzero at the **specified** seed and supported inside $V$. Every summand depends on a set $S$ with $\prod_{i\in S}(p_i-1)\le r^2$, so $|S|\le\lfloor 2\log_2 r\rfloor$. Taking the union over seeds and detectors now proves the bound. This pointwise extension is a written proof.

## A family of signed formulas

For each $b\ge1$, build a Boolean circuit computing the code on $b$ free message bits. Use modular Horner evaluation at the $p$ field points, followed by the binary inner products. All residues have $O(\log p)$ bits. Even a lookup table for a single modular arithmetic gate can be built with polynomially many binary gates since $p=O(b+1)$. Repeat for the polynomially many gate positions.

Name each gate with a variable. Assert equivalence to its inputs by its truth table, forbidding each incorrect tuple with one clause. At fan-in at most two this has width at most three. Give each of the $N$ output positions a designated variable using copies as necessary. There is no constraint on the input message. The length $L$ is polynomial in $b$, and $2^b$ assignments satisfy the formula, one forced extension per message.

Consider any map from assignments to assignments fixing every model. For example, a sequence of overwrites guarded by actual clause failures fixes every model, since no guard fires there. Project the map to its code output positions. If its **entire success set** is a predicate of at most $t$ independent binary parity observations, that set is a union of cosets as above. At each original model the map succeeds and returns the original label. So the count applies with $M=1$. Even if only a union of sound certificates is proposed, the same obstruction holds whenever the certified outputs must contain every label.

It follows that polynomially many maps with polylogarithmic $\ell$ and $t$ cannot cover all these model labels in this manner for unbounded $b$. For circuits of fan-in two and depth $d$, one may use $\ell\le 2^d$. The bound concerns dependence of the **final** outputs. A sequence of individually local updates may build up global dependence.

## What gets around the obstruction

- Generating the entire extension from the free message bits succeeds on every seed. This uses global dependence in some output positions.
- To separate one-sided visibility from preserving every label, add a guard variable forced to zero by a unit clause. When the seed guard is zero, copy the assignment. Otherwise return the fixed valid extension of the zero message, including the correct auxiliary values and zero guard. Every model is fixed and every output reads at most two bits. The guard itself is a degree-one nonzero test certifying one label. It does not certify the other labels. The replay checks this on the guard and code coordinates. Computing this particular fixed extension is easy because the encoder is explicit.
- An arbitrary solution-preserving map may merge many labels. The theorem does not require a solver to keep them distinct. The open problem is to build an effective map from the original formula without already knowing a model.

The family itself is easy to satisfy. The lower bound concerns the joint demands of local output dependence, simple visibility and full coverage. It gives no lower bound on unrestricted SAT time.

## Verification and related work

The finite shrinking and conditional reading steps are [formalized](CodedTransport.lean). The count, translation, circuit family and separations are written arguments. The [finite tests](coded-transport-experiments.json) illustrate the scope. Classical related questions include [local sampling of good codes](https://www.khoury.northeastern.edu/home/viola/papers/LoV.pdf) and [constant-depth proof systems](https://people.iith.ac.in/karteek/assets/pdf/VerifyingProofsConstantDepth.pdf). Here the quantity bounded is the number of distinct outputs on certified seeds, with no distribution requirement. Our explicit code has vanishing rate. No historical priority claim is made.
