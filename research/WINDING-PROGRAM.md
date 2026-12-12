# The expressive power of a single winding obstruction

[Graph construction and converse](winding_program.py) · [Lean](WindingProgram.lean) · [Checks](check_winding_program.py) · [Outputs](winding-program-experiments.json) · [Definitions](WINDING-LIFT.md)

**Characterization for review.** The Boolean functions represented by *failure* of a mod-four winding assignment to have an admissible mod-eight child, with the free parent bits specified by affine functions of the input, are equivalent up to polynomial construction and size to binary span programs. The lower construction always supplies an admissible parent. It can even use literal and constant substitutions in a suitable forest. In the opposite direction we count an invalid parent as failing.

A binary span program has a target vector and a list of vectors, each available under a specified input literal or always available. It accepts when the target is in the binary span of the available rows. This classical model is due to [Karchmer and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KW93/proc.pdf). We use ordinary nonmonotone programs. No conjecture about their lower bounds is needed.

## From a graph to a program

In the notation of [the lifting theorem](WINDING-LIFT.md), write the parent $u=b+2p$ with fundamental parities $b$ and affine bits $p$. Beyond length ten every residue of the right parity is allowed modulo eight. Indeed odd lengths at least nine allow $\pm1,\pm3$, and even lengths at least twelve also allow four. Thus one can enumerate simple cycles through length ten. For each, enumerate the at most $2^{10}$ settings of the parent bits on its chords. With those bits fixed the cycle gives no condition, an equation $az=d$ on the new bits, or the contradiction $0=1$. Use the augmented equation vector $(a,d)$ under the corresponding conjunction of tests. The child equations are inconsistent iff $(0,1)$ is in the span of the available vectors, by binary elimination. `rejection_rows` returns this intermediate representation.

Here are explicit conversions to ordinary literal controls. For a condition requiring a parity of input bits, use a layered graph with two states per layer. Start at parity zero and move from a state to its XOR with the next bit using an edge under the corresponding literal. At each fixed input this is a matching between adjacent layers. Concatenate such tests in series at their designated endpoints for conjunction, using private vertices. They connect start to finish as an undirected graph exactly when all tests pass. Constants can be simplified first.

To guard a vector $v$, give each private graph vertex its own coordinate except at the start, whose coordinate is deleted. Insert the binary edge incidence rows under their controls, with zero in the program coordinates. Insert one unconditional row with $v$ and the finish coordinate. To cancel private coordinates while using this last row, finish must connect to start. Necessity follows by summing coordinates in the finish component if it excludes start. Sufficiency follows by summing along a path. A condition known to be true just supplies $v$ directly. Private coordinates are disjoint between guards and the span target is padded with zeros. This proves the upper translation.

## From an arbitrary program to a graph

Write the program rows as $a_i$ and the target as $h$ in dimension $d$. The program rejects iff there is a separator $y$ with $h y=1$ and $a_i y=0$ on every enabled row. This is the elementary dual of span membership, extending a basis of the row span when $h$ lies outside it. More generally use equations $a_i y=b_i$, including the target equation always enabled. We build one graph in which the parent has a child exactly when these equations are consistent. Therefore **program acceptance equals failed lifting**.

### Base cycles

Make a bouquet of edge-disjoint cycles with a single common vertex. Each cycle is simple with its own other vertices. Pick a traversal on each.

* One triangle with prescribed total $1$ modulo four forces $1$ modulo eight.
* Each coordinate $j$ has a length-twelve cycle of total zero modulo four. Its lifted total can be $4y_j$, with either bit allowed.
* Each equation has two private length-six cycles with the same parent total $s_i$, zero when enabled and two when disabled. Call their lifted totals $p_i,q_i$.

For each equation require total zero modulo eight around the word consisting of its selected coordinate cycles once each, four traversals of the triangle if $b_i=1$, then its two private cycles in opposite directions. Thus
$$
4\left(\sum_{j:a_{ij}=1} y_j+b_i\right)+p_i-q_i=0\pmod 8.
$$
An enabled pair forces $p_i=q_i=0$ by the length-six test. A disabled pair permits either $+2$ or $-2$ independently, so the difference supplies zero or four at will. Private choices do not affect other equations. Each word already has total zero modulo four.

### Enforcing each word by an ordinary simple graph

Write its closed vertex sequence as $v_0,\ldots,v_{k-1},v_0$. Here $k$ is even and at least twelve, the $v_i$ can repeat, but consecutive vertices are distinct. Make five new rings of length $k$ with distinct vertices at each position and layer. Join corresponding positions successively from the word through all five rings. Cap the fifth ring by a new center adjacent to the even positions. All added vertices are private to this word. The ring strips have square faces, as does the cap. Repeated vertices on the word never identify new vertices or create parallel edges.

Every admissible mod-eight child has zero total on every square. Summing around one strip transfers the word total to the next ring by cancellation of radial edges. The cap squares sum to the final ring, forcing total zero. This direction does not assume that there are no other short cycles.

Conversely put the desired totals on one edge of each base cycle with zeros elsewhere. Copy the word edge labels horizontally onto every ring, assigning zero radially. Around the cap extend by prefix sums, assigning the outward edge from the center to even position $j$ the sum of the first $j$ word labels. This is consistent exactly because the word total vanishes. Apply this construction both modulo four for the parent and modulo eight for a proposed child. Reduction commutes with it. Normalizing on any fixed spanning tree gives the desired chord coordinates.

**Check every cycle.** A closed walk avoiding cap centers projects back to the bouquet by collapsing radial links and copying ring edges to the corresponding word steps. Its sum is unchanged and only radial steps disappear. Their number is even by layer parity, so the allowed set for the projected length is contained in the original one. The bouquet tests suffice by decomposition into simple cycles and reversals. A simple cycle touching a center and the bouquet has length at least twelve, since they are six layers apart in both directions. It has the right parity. To see this globally, propagate the potential for edge labels minus one modulo two from the bouquet, alternating along radial edges. At each cap all even-position prefix labels give the same required center potential since the index is even. All cycles of length at least twelve therefore pass. A cycle touching a center and avoiding the bouquet stays inside one disk. Within the positive layers the labels are exact potential differences by prefix summation, and the ring-and-cap graph is bipartite. Its sum zero is allowed. This completes the sufficiency argument for both precisions.

The mod-four family is affine because changing a switch adds two on a specified list of edges, followed by linear forest normalization. For literal substitution use the tree containing every base cycle except its labeled edge, all outward radial links and just the link to cap position zero per disk. All tree labels vanish. Each remaining edge depends on at most one switch, since each disk implements one equation. The implementation instead uses a standard BFS tree and returns the resulting affine coordinates.

## Costs and limits

For explicit input length $B$ plus two, the graph-to-program direction has at most $2^{10}B^{10}$ cycle settings up to constant factors, $O(B)$ additional states per guard and $O(B^{11})$ total coordinates and rows. Even dense vectors, Gaussian elimination and sequential table manipulations admit a loose fixed polynomial bit bound, for example $O(B^{50})$ with direct indexed loops for construction and elimination on bit arrays. In the other direction each word length is linear in the number of nonzero row entries plus a constant. There are only five layers per word. The graph has linear size in the listed rows, dimensions and nonzeros. Constructing its coordinates, the affine substitution and a child from a separator fits the same loose bound. Polynomial-time evaluation at a fixed input follows in both directions.

For an arbitrary choice of the original input bits, existence of **some** rejecting setting of a span program already captures SAT. For a direct example, give every clause its own terminal path as in [the network construction](WINDING-NETWORK.md), enabled edge by edge when the literal is false. The target is the incidence of the terminal pair, and the available vectors are edge incidences. A path supplies the target by summation. Disconnection precludes it by summing on the start component. Include an unconditional terminal edge for an empty clause. Every satisfying assignment disconnects the terminals and conversely. This distinction prevents using the characterization as a polynomial SAT claim.

A successful mod-eight child on the disk construction need not realize an integer coloring in the given class. Take the three enabled binary equations $y_1=1$, $y_2=1$, $y_1+y_2=0$. Modulo eight the two shared cycle totals $4,4$ work. For an actual coloring all square relations must hold over the integers. The triangle total must be $1$ and the enabled private totals zero, by their lengths and prescribed residues. Thus both single-coordinate words force shared totals $-4$, and the third word cannot have sum zero. Use the [pinned construction](WINDING-LIFT.md) or [connectivity construction](WINDING-NETWORK.md) when a terminal coloring guarantee is needed.

[Tests](check_winding_program.py) enumerate the controlled spans and all candidate children on three small graphs. In the other direction they test every switch setting on three assembled graphs up to 598 vertices. They compare brute-force equation solutions with elimination of actual square and bouquet equations. In positive cases a full mod-eight vector is independently separated by the short-walk oracle, including cycles not named as faces. In negative cases inconsistency on a subset of actual cycles suffices. Lean checks the six-cycle switch, its simultaneous elimination with shared variables, and telescoping across a strip. The full graph equivalence, guard construction, and cost arguments remain written proofs. This is AI-assisted research for review, with no claim to priority.


## Repair by private carries and folded heights

For related boundary extension questions compare [Three-coloring triangle-free graphs on surfaces VI](https://www.sciencedirect.com/science/article/pii/S0095895623000965). The use of winding constraints on quadrangulations has a long history. Here the boundary is a word that can traverse a base cycle repeatedly. We explicitly choose and fill each disk, without any hypothesis that the assembled graph embeds in a fixed surface.

**Stronger theorem.** For every binary span program we can construct a graph and a family of prescribed mod-four parents such that for *every* input the following are equivalent.

1. The program rejects.
2. Its parent admits a mod-eight child.
3. Some proper coloring has that mod-four parent.

Every separating vector yields a coloring. Every compatible coloring returns a separating vector by reading the length-twelve coordinate totals modulo eight and dividing by four. The construction is uniform over inputs. It allows us to reselect auxiliary high bits. We make no claim that every particular child is realizable.

Use `Program(..., exact=True)`. For an equation of weight $k$ and right side $b$, add
$$
R=\left\lfloor (k+b+1)/2\right\rfloor
$$
private length-twelve cycles, each prescribed zero modulo four. Append **two** traversals of each to the boundary word. For modified word length $K$ use $K/2+1$ rings. Twice each new total vanishes modulo eight, so every child must still solve the same enabled equations. The parent is admissible by the same projection argument. The extra depth only increases the distance to a cap.

Conversely take a separator $y$. Choose shared integer windings $4y_j$ and triangle winding one. For each equation let $T$ count selected coordinates with $y_j=1$ and let $e=(T+b)\bmod 2$. An enabled equation has $e=0$. Use $p=q=s$ for $e=0$, and $p=2,q=-2$ for $e=1$ (necessarily disabled). The uncorrected winding sum is $4(T+b+e)$. The integer $c=(T+b+e)/2$ is between zero and $R$. Give the first $c$ private cycles winding $-4$, the others zero. Their repeated traversals contribute $-8c$, so the entire word now has winding zero **over the integers**. The correction costs linear space before filling the word.

Color each base cycle of length $l$ and chosen winding $w$ by taking $(l+3w)/2$ steps $+1$ and the rest $-1$, starting at the common vertex with color zero. Each count is integral and in range. Lift the signed steps of each boundary word to integer prefix heights, starting at zero. They return to zero, even when the word visits the same vertex many times. Repeated visits can have different heights but always agree in color. A height at position $i$ has magnitude at most $\min(i,K-i)$.

To fill a ring, replace each height $z$ by $z-1$ for $z>0$ and by $z+1$ otherwise. Vertical edges now have unit differences. Adjacent integers still map to adjacent integers, including the pair $0,1$ which is exchanged. After $K/2$ applications all heights are between $-1$ and $1$. One more puts every height in $\{0,1\}$. The final ring alternates, so the even positions agree. Give the cap center the opposite height. Reducing modulo three yields a proper coloring of the entire graph.

To check its class, subtract the desired mod-four labeling from the coloring's winding labeling in forest coordinates. The difference has zero sum on each base cycle and each square. It is therefore a potential difference on the bouquet. Extend the potential to each next ring along the radial links. The strip squares enforce every horizontal link. The cap squares make the extensions to the center agree. Thus the difference vanishes on all cycles. This argument also works modulo eight for the specific child chosen by the construction.

With $S$ the explicit program and input length plus two, the sum of modified word lengths is $O(S)$ and the sum of their squares is $O(S^2)$. This bounds vertices and edges, including all layers. Reading the switch bits, elimination for a separator or inconsistency, filling the disks, computing coordinates, and checking each edge and parent use polynomially many operations on $O(S)$-bit quantities. A loose $O(S^{20})$ total bit and space allowance suffices even with sequential table scans. The graph is built once. The affine map is obtainable by evaluating the parent at zero and each input unit vector. One may also split long binary sums into unconditional partial-sum equations of weight at most three, enabling the final test only under its original control. Each resulting word then has bounded length, giving a linear number of graph elements. The implementation uses the quadratic-size version.

**Consequence.** Composing both translations converts the entire single-step acceptance predicate of any given graph into a family of genuine coloring requests on another graph of polynomial size. It preserves the existence of an immediate lift at each specified input. It need not produce a coloring of the source graph, and it gives no efficient choice among all input settings. The construction controls only the carries it deliberately introduces.

The repaired tests cover all 96 switch and candidate-vector pairs in three systems, recovering 51 colorings with the required winding data. A failed vector test is not a search over all graph colorings. Necessity uses the square and base-cycle proof above. Lean additionally verifies the integer reserve, preservation of unit steps, the iterated height bound and the final two-value range. Assembly of the global coloring, the normalization argument and all complexity bounds remain written proofs.


An additional [standalone stress test](stress_winding.py) runs the four-path example through all 168 spanning trees (1,344 parent tests, 336 checked failures). It then uses signed clauses to build a controlled incidence system, enumerates cuts on the tiny input graphs, and checks the repaired coloring and parent on the corresponding large graphs, up to 16,087 vertices. Run `python -E -B research/stress_winding.py` separately. This extra check is outside the automated verification count.


The standalone test also compares all three lift steps through modulus sixteen with simple-cycle enumeration on 162 seeded graphs of orders six through fourteen. It checks both scaled four-path failures at modulus eight and compares complete winding sets with brute-force coloring on the smaller random graphs.
