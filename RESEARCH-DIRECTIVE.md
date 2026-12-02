# Standing objective for SAT research

Seek a deterministic algorithm for unrestricted Boolean satisfiability that decides correctly and recovers a satisfying input assignment on positive instances. A sufficient result is a total worst-case bit bound $O(L^c)$ for explicit input length $L$ and one fixed constant $c$. Accept loose exponents, redundant states, and supersets of candidates when construction and use fit that bound.

Track both the prescribed-probe problem on fixed asymmetric blocks and the case of unbounded simultaneous constraints or rank deficiency. Pursue them jointly when a representation allows it. Assess graph, algebraic, and other representations by their ability to eliminate exponential work.

For a proposed algorithm, account for preprocessing, all branches and updates, arithmetic and coefficient sizes, witness recovery, and working memory. Substitute the worst-case growth of every parameter. Prefer extending a proven bound to the next obstacle over optimizing its exponent.

At each major checkpoint record the theorem, verification and attribution, a sufficient upper bound, the restrictions removed, its behavior on unrestricted inputs, the precise remaining obstruction, and the next discriminating experiment or proof obligation. Preserve independently replayable work in Git and check central mathematical statements in Lean. A counterexample limits the specified method. State separately what remains unknown about other methods.

Use High or Very High for ordinary research. Seek the user's approval for Ultra only at a specific mathematical obstacle supported by evidence.
