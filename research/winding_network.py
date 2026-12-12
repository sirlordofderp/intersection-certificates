"""Compile vertex-controlled connectivity into a single winding extension."""
from winding import Graph


class Network:
    """Input graph on 0..n-1, with distinct terminals 0 and 1 always active."""
    def __init__(self, n, edges):
        if n < 2:
            raise ValueError("need two terminals")
        self.input = Graph(n, edges)
        # Even vertices 0..n-1 and middle. The two odd seam vertices are u,v.
        mid, u, v, cap, hub = range(n, n+5)
        self.special = mid, u, v, cap, hub
        arcs = [(0, u), (u, mid), (mid, v), (v, 1), (cap, u), (cap, v)]
        self.connectors = {}
        size = n+5
        for a, b in self.input.edges:
            arcs.extend(((a, size), (b, size), (cap, size)))
            self.connectors[size] = a, b
            size += 1
        # Keep the control bit of an isolated vertex visible on a cycle.
        for a in range(2, n):
            if not self.input.nb[a]:
                arcs.extend(((a, size), (cap, size)))
                self.connectors[size] = a, a
                size += 1
        self.paths = {}
        for i in range(n+3):
            length = 2 if i in (u, v) else 4
            p = (hub, *range(size, size+length-1), i)
            size += length-1
            arcs.extend(zip(p, p[1:]))
            self.paths[i] = p
        self.graph = Graph(size, arcs)

    def parent(self, inactive):
        """inactive is a set of input vertices. Return canonical BFS coordinates."""
        if any(i < 2 or i >= self.input.n for i in inactive):
            raise ValueError("terminals must be active")
        g = self.graph
        mid, u, v, _, hub = self.special
        labels = {mid: 2, u: 1, v: 3, **{i: 2 for i in inactive}}
        first = {self.paths[i][1]: h for i, h in labels.items()}

        def step(i, j):
            return (first.get(j, 0) if i == hub else 0) - (first.get(i, 0) if j == hub else 0)

        height = [0] * g.n
        for i in sorted(range(g.n), key=g.depth.__getitem__):
            for j in g.nb[i]:
                if g.depth[i] < g.depth[j] and (min(i, j), max(i, j)) in g.tree:
                    height[j] = height[i] + step(i, j)
        return tuple((height[i]+step(i, j)-height[j]) % 4 for i, j in g.chords)

    def recover(self, inactive):
        """A path between the terminals blocks lifting. Otherwise build exact signs."""
        parent = self.parent(inactive)
        seen, todo = {0}, [0]
        while todo:
            for j in self.input.nb[todo.pop()]:
                if j not in seen and j not in inactive:
                    todo.append(j)
                    seen.add(j)
        if 1 in seen:
            return None
        mid, u, v, cap, hub = self.special
        f = {i: (0 if i in seen else 2 if i in inactive else 4) for i in range(self.input.n)}
        f.update({mid: 2, u: 1, v: 3})
        h = {i: -4-a for i, a in f.items()}
        h[cap] = -6
        h[hub] = 0
        for c, (i, j) in self.connectors.items():
            h[c] = -7 if 4 in (f[i], f[j]) else -5
        for i, p in self.paths.items():
            length = len(p)-1
            plus = (length + 2*f[i] - 4) // 2
            for j in range(1, length):
                h[p[j]] = 2*min(j, plus)-j
        colors = tuple(h[i] % 3 for i in range(self.graph.n))
        assert tuple(x % 4 for x in self.graph.winding(colors)) == parent
        return colors


def clause_paths(formula):
    """Internal vertices carry literal occurrences. A true literal disables its vertex."""
    edges, control = set(), {}
    for clause in formula:
        prev = 0
        for x in clause:
            if not x:
                raise ValueError("zero is not a literal")
            i = len(control) + 2
            edges.add((prev, i))
            control[i] = x
            prev = i
        edges.add((prev, 1))
    return Network(len(control)+2, sorted(edges)), control
