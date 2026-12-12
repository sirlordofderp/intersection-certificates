# A logarithmic-rank false positive for every signed triple system

[Lean core](CutGram.lean) · [Finite checks](check_cut_gram.py) · [Replay](cut-gram-experiments.json) · [Why this system arises](WINDING-PROGRAM.md)

**Theorem for independent review.** Consider the binary matrix relaxation below of the simultaneous cut problem. Every signed CNF on $n\ge 3$ occurring variables with exactly three distinct underlying variables per clause has a deterministically constructible feasible matrix of rank at most
$$
2\lceil\log_2(2n)\rceil+1.
$$
The same construction works for the formula containing *every* signed triple, which is unsatisfiable. By contrast a feasible rank-one matrix exists exactly for a satisfiable instance. Hence even a polynomial bound on the number of binary vectors in the column space does not make this relaxation sufficient.

## 1. Exact problem and the relaxation

Draw one separate three-edge path per clause from $s$ to $t$, using private internal vertices. Label its edges by the three signed literals. An assignment enables an edge when its literal is false. The assignment satisfies the formula iff its enabled edges disconnect the terminals.

A binary vertex labeling $y$ with $y_s=0,y_t=1$ specifies a cut. Write $d_e$ for the binary incidence vector of edge $e$. The cut is compatible with some assignment iff
$$
(d_e^T y)(d_f^T y)=0
$$
for every pair carrying opposite literals. Indeed each cut edge requires a true literal. There is no conflict precisely when these truth requests are consistent. Every path crosses the cut and a satisfying assignment supplies a cut by reachability. This is the dual separator problem for the incidence span program.

Write $X=yy^T$ and retain the following constraints, all over $\mathbb F_2$.
$$
X=X^T,\qquad X_{s,*}=0,\qquad X_{tt}=1,\qquad
X_{vt}=X_{vv}\quad(\text{all }v),\qquad
d_e^T X d_f=0\quad(\text{opposite literals}).
$$
With rank one this is exact because the $t$ column and row reconstruct the matrix. The relaxation drops rank one. It can even impose the logarithmic rank cap in the theorem. This is a binary bilinear model. Real positive semidefiniteness, stronger moment hierarchies and extra constraints are outside the claim.

## 2. A common set of spaces for all signed triples

Let $m=\lceil\log_2(2n)\rceil$, $K=\mathbb F_{2^m}$ and take any nonzero binary linear functional $\tau$ on $K$. Pick distinct nonzero slopes $a_i$ with $\tau(a_i^{-1})=1$. There are $2^{m-1}$ choices. For any distinct three slopes $a,b,c$,
$$
ab\ne c(a+b),
$$
since equality gives $1/c=1/a+1/b$, contradicting the common functional value.

On the binary vector space $K^2\oplus\mathbb F_2$ use
$$
B((x,y,e),(z,w,f))=\tau(xw+yz)+ef,\qquad h=(0,0,1).
$$
This symmetric pairing is nondegenerate. Varying either field coordinate and using nonzero $\tau$ detects any nonzero opposite field coordinate. Pairing with $h$ detects the last bit. Furthermore $B(v,v)=B(v,h)$ for every $v$, and $B(h,h)=1$.

For the two signs at slope $a$ take
$$
U_a=\{(x,ax,\tau(a^2x)):x\in K\},\qquad
W_a=\{(x,ax+a^2e,e):x\in K,\ e\in\mathbb F_2\}.
$$
In the field coordinate $e$ denotes zero or one. These are orthogonal by expansion, and their dimensions $m$ and $m+1$ sum to the ambient dimension, so each is exactly the other's orthogonal complement.

**Any three signed spaces at distinct slopes span the entire ambient space.** To prove this, consider a vector $(z,w,f)$ orthogonal to each of the three. For a positive sign it belongs to $W_a$, so $w=az+a^2 f$. For a negative sign it belongs to $U_a$, so $w=az$ and $f=\tau(a^2z)$.

If $f=0$, two distinct slopes already force $z=w=0$. Suppose $f=1$. Two negative signs would force $z=0$, incompatible with either negative sign's last bit. The remaining cases have two positives, say $a,b$. Their equations give $z=a+b$ and $w=ab$. A third positive at $c$ would similarly give $z=a+c$, impossible. A negative at $c$ gives $ab=c(a+b)$, also impossible. Thus the orthogonal complement of the sum is zero.

## 3. Assemble a matrix and account for cost

Give $s$ vector zero and $t$ vector $h$. For each clause independently choose one vector from each signed space on the path so the three sum to $h$. This is possible by the preceding result. Use the two partial sums as vectors at its private vertices. Set $X_{ij}=B(v_i,v_j)$ for these vertex vectors. All terminal and diagonal conditions follow from the pairing. Each opposite-literal equation is a pairing of an element of $U_a$ with one of $W_a$, hence zero even across paths. The Gram factorization bounds rank by $2m+1$. In particular even on the full contradictory example the column space has fewer than $32n^2$ vectors, none a genuine witness.

The underlying [finite field existence and construction facts](https://web.stanford.edu/~marykw/classes/CS250_W19/readings/Forney_Introduction_to_Finite_Fields.pdf) are classical. For explicit input length $L$ plus two, $2^m<4n\le4L$. Trial division of monic degree-$m$ binary polynomials by all monic candidates up to half that degree is sufficient to find an irreducible one in polynomial bit cost. Multiplication, reduction, testing inverses by enumeration, and the selection of slopes can all use tables of polynomial size. One can enumerate the first two space vectors per clause in $O(n^2)$ trials and test membership of the third directly. Even using sequential tables, dense matrix construction and binary elimination, a loose $O((L+2)^{16})$ bit allowance covers the construction and verification of this **relaxed** solution. No SAT decision bound follows.

For comparison, orthogonality over finite fields is an established subject, including [work on orthogonality dimension and minrank](https://drops.dagstuhl.de/storage/00lipics/lipics-vol254-stacs2023/LIPIcs.STACS.2023.20/LIPIcs.STACS.2023.20.pdf). Here the distinctive question is whether path sums and orthogonality for opposite signs force a genuine cut. The counterexample concerns the specified constraints only. No priority claim is made.

## 4. A unique model outside the whole proposed search

**Stronger witness obstruction.** For every $n\ge 3$ there is also a *satisfiable* instance with exactly one model and a feasible matrix of the stated rank bound whose entire column space contains no compatible cut.

Take every triple and every sign pattern except the all-negative pattern. All variables true is the unique model, since any false variable participates in a triple on which the falsified sign pattern was retained. For a clause with signs $(+,-,-)$ choose the first edge increment zero. This is possible because $W_b+W_c$ is the whole space for distinct slopes. Indeed the orthogonal complement is $U_b\cap U_c=0$, as the first two field coordinates already force $x=0$. Equivalently choose $(x,bx,0)$ and $(x,cx+c^2,1)$ with $(b+c)x=c^2$. They sum to $h$.

In the resulting matrix the first internal vertex of that path has the same zero row as the source. No vector in the column space cuts its first edge. In the unique model the other two literals are false, so any compatible terminal cut has to cut that first edge. This is impossible. Thus even enumerating the full polynomial-sized column space of an arbitrary feasible low-rank output cannot guarantee recovery. The argument does not preclude a different algorithm that always selects a better matrix.

## 5. Scope of verification

Lean checks intersection of the two positive lines, the negative-line obstruction, all eight choices of signs in the nonzero last-coordinate case, exclusion of the reciprocal equality and the pairing cancellation. Field selection, dimension and rank arguments, cut equivalence, assembly and complexity are written proofs.

The replay constructs every signed triple for $n=3,4,8,16$, checks all sign-space orthogonalities, every triple's span and each path's sum, and computes the rank of the bilinear form on the span of the resulting vertex vectors. This equals the full matrix rank by expressing the vertex vectors in a basis of their span and conversely. The ranks are $5,7,9,11$. The last instance has 4,480 clauses and 8,962 path vertices. Every assignment falsifies one sign pattern on any fixed triple.

The planted family uses the same four field sizes. On the seven-clause instance with three variables the replay independently checks all truth assignments and all 32 vectors of the constructed rank-five column space. Exactly one assignment satisfies the formula and zero vectors specify a compatible cut. A different theorem would have to guarantee a genuine witness is present when needed, or use more information than the displayed equations. This note is part of the AI-assisted winding investigation.
