# Connectivity inside a single lift

[Definitions and fixed-parent algorithm](WINDING-LIFT.md) · [Implementation](winding_network.py) · [Lean](WindingNetwork.lean) · [Replay](winding-network-experiments.json) · [Span programs](WINDING-PROGRAM.md)

**Theorem for review.** From any undirected simple graph $H$ with distinct terminals $s,t$, construct in polynomial time a simple graph $G$ of linear size and an injective affine family of admissible mod-four parents indexed by which nonterminals are active. For every setting, the following are equivalent.

1. There is no active $s$–$t$ path, taking both terminals active.
2. The parent admits a mod-eight child.
3. A proper 3-coloring realizes the parent modulo four.

The construction gives a coloring by a single reachability computation and local arithmetic. On one linear-size family of examples, **both** the successful and failed parents require at least $(3/2)^k$ affine pieces for exact union representations. A switching network evaluates the same predicate with $O(k)$ vertices.

## The graph

Use the following vertices and paths, all internal vertices private unless identified explicitly.

* Each input vertex is an even vertex. For each input edge $ij$ create an odd connector joined to $i,j$. Give each isolated nonterminal a private odd connector.
* Add the path $s,u,m,v,t$, with $m$ even and $u,v$ odd. Join a cap $C$ to every odd vertex. Call this entire bipartite subgraph the rim.
* From a separate hub $B$ draw a spoke of length four to every even vertex except $C$, and one of length two to each of $u,v$.

Prescribe winding offsets by a directed labeling modulo four. Set rim labels zero. On spokes directed out from $B$ put the following totals on their first edges, with all other segments zero.

| Endpoint | Active input | Inactive input | $u$ | $m$ | $v$ |
|---|---|---|---|---|---|
| Total | 0 | 2 | 1 | 2 | 3 |

Forest normalization gives the parent. The free digits of its coordinates are affine functions of the inactive bits since each bit changes a label by two. The difference between any two spoke totals can be read on a closed walk returning along the connected rim and the other spoke. The spoke to $s$ has fixed total zero, proving injectivity. Each rim walk has parity fixed by the bipartition. The parity of a spoke total matches its endpoint's rim parity, and all spoke lengths are even. This gives the required parity on every cycle. A four-cycle must lie on the rim, where its sum vanishes. All longer cycles allow both residues of the correct parity modulo four.

## Necessity

On the rim, every mod-eight child is a difference of vertex potentials. Indeed prescribe potential zero at $C$ and assign each odd neighbor its value along the cap edge. At each other even vertex extend via any odd neighbor. Two distinct choices agree by the four-cycle through $C$, whose winding must be zero. Subtract the resulting potential differences to zero the rim. The new spoke totals reduce to the prescribed ones up to a common shift, since all their pairwise differences agree. Shift the hub potential to remove the common shift and further normalize the spoke to $s$ to zero modulo eight.

The four successive spoke differences along $s,u,m,v,t$ are $+1$ modulo four. Their closed walks each have length seven, so each difference is exactly $+1$ modulo eight. The totals at $s,t$ differ by four. At adjacent active vertices of $H$ the two spokes and connector give length ten. The difference is zero modulo four and must be zero modulo eight, since the only choices at length ten are $0,\pm2$. Equality propagates along every active path, excluding an active connection.

## Sufficiency and actual signed reconstruction

Mark vertices reachable from $s$ among active vertices. Give marked vertices $f=0$, inactive vertices $f=2$, and the other active vertices $f=4$. Thus $f(s)=0,f(t)=4$ and adjacent values differ by at most two. Extend by $f(u)=1,f(m)=2,f(v)=3$.

Use height $-4-f(i)$ at the spoke endpoints, $-6$ at the cap and zero at the hub. Set an ordinary connector to $-7$ if either endpoint has value four, otherwise $-5$. These heights differ by exactly one on all rim edges, including the extra path. Give the spoke to $i$ signed steps of total
$$
(-4-f(i))+3f(i)=2f(i)-4.
$$
This fits the specified length and parity even at $u,v$. Reduce partial sums modulo three to color the spoke, starting at the hub. Its endpoint agrees with the rim height modulo three. After subtracting the rim height differences from the signed steps, each spoke has total $3f(i)$ and the rim is zero. Thus the winding has the prescribed residues. This proves (1) implies (3), and (3) implies (2) for any graph.

## A simultaneous lower bound on explicit affine lists

Make two parallel branches between the terminals. The first consists of $k$ successive diamonds with all junctions active. Each diamond has two parallel alternatives, each through one private switch vertex. The second branch has $k$ parallel paths, each through two private switches in series. This uses $4k$ independent switches. The first branch conducts if every pair contains an active switch. The second conducts if some pair has both active. Either connection kills the lift.

Fix all second-branch switches inactive. There are $3^k$ dead settings on the first branch. An affine subspace contained in this set projects on each pair to an affine subset of three points, hence at most two points. It has at most $2^k$ settings. Covering all dead settings thus takes at least $(3/2)^k$ flats. Now fix the first branch inactive. The successful settings on the second branch forbid both active within each pair, giving the identical argument. Intersecting ambient affine pieces with the indicated restrictions and pulling back through the parent map preserves affineness. This reasoning also applies after any change of forest, which acts affinely on the free digits at fixed parity.

This limits exact lists, including exact learning by a union of failed flats. It gives no lower bound for a method retaining just one witness, a circuit, or a general decision algorithm. In particular this family has a very small circuit.

## Signed SAT and what it costs

For each signed clause make a separate terminal path with one internal vertex per literal occurrence. Disable a vertex exactly when its literal is true. An empty clause gives a direct edge, and duplicate direct edges can be merged. The formulas with no clauses have no terminal path. The parent varies affinely with the original assignment, and admits a child precisely for the satisfying assignments. For exact width three the same underlying graph works for every formula with the given number of clauses. Only the input wiring varies. Every occurring variable can be read back from an occurrence. This construction realizes existential selection on a **specified affine family**. Section 4 of [the first note](WINDING-LIFT.md) handles hardness without that extra restriction.

For explicit input length $B$ including the wiring, graph and incidence counts are $O(B+1)$. Each fixed choice requires one traversal and forest and height arithmetic with $O(B+1)$-bit operands. Even sequential scans and explicit expansion of the affine map by individual coordinate differences fit $O((B+2)^{12})$ bit operations and space. For unrestricted signed inputs there may be $2^n$ choices on $n$ original variables. The analysis supplies no polynomial bound for selecting one. The underlying series and parallel Boolean logic is classical, compare [Shannon's switching circuits](https://doi.org/10.1109/EE.1938.6431064). The winding realization and the two affine-list bounds are research claims for review.

The [independent suite](check_winding_network.py) compares all 274 settings on labeled input graphs of orders two through four with exhaustive cut search, the general winding algorithm and signed reconstruction. It includes isolated vertices, signed control sharing, empty clauses and both branches together. For the larger two-branch example the general lift constructor runs at selected settings, with connectivity, admissibility and reconstruction checked throughout. Lean verifies the modular steps, propagation and cut-based terminal values on arbitrary relations under symmetry, and the connector arithmetic. Graph assembly and the affine-list argument are written proofs.
