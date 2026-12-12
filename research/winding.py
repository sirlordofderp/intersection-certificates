"""Cycle winding experiments for finite simple graphs. Vertices are 0..n-1."""
from collections import deque
from itertools import product
from typing import NamedTuple

from clause_intervals import dense_cnf
from parity_sat import insert, lift, parity, to_three
from quadratic_witness import kernel
from quotient_sat import normalize


def centered(x, modulus):
    return (x + modulus // 2) % modulus - modulus // 2


def allowed(length, x, modulus):
    return (x - length) % 2 == 0 and 3 * abs(centered(x, modulus)) <= length


class Graph:
    """BFS forest, chords oriented by increasing index, and chord coordinates."""
    def __init__(self, n, edges):
        self.n = n
        self.nb = [set() for _ in range(n)]
        for i, j in edges:
            if not (0 <= i < n and 0 <= j < n) or i == j or j in self.nb[i]:
                raise ValueError("expected simple graph")
            self.nb[i].add(j)
            self.nb[j].add(i)
        self.nb = [sorted(row) for row in self.nb]
        self.edges = [(i, j) for i in range(n) for j in self.nb[i] if i < j]
        self.roots, self.depth, self.tree = [], [-1] * n, set()
        for root in range(n):
            if self.depth[root] >= 0:
                continue
            self.roots.append(root)
            self.depth[root] = 0
            todo = deque([root])
            while todo:
                i = todo.popleft()
                for j in self.nb[i]:
                    if self.depth[j] < 0:
                        self.depth[j] = self.depth[i] + 1
                        self.tree.add((min(i, j), max(i, j)))
                        todo.append(j)
        self.chords = [e for e in self.edges if e not in self.tree]
        self.index = {e: i for i, e in enumerate(self.chords)}
        self.r = len(self.chords)
        self.base = tuple((self.depth[i] + self.depth[j] + 1) % 2
                          for i, j in self.chords)

    def row(self, walk):
        a = [0] * self.r
        for i, j in zip(walk, walk[1:]):
            edge = min(i, j), max(i, j)
            if edge in self.index:
                a[self.index[edge]] += 1 if i < j else -1
        return tuple(a)

    def value(self, u, i, j):
        e = min(i, j), max(i, j)
        return 0 if e in self.tree else u[self.index[e]] * (1 if i < j else -1)

    def check(self, colors):
        return (len(colors) == self.n and all(c in (0, 1, 2) for c in colors)
                and all(colors[i] != colors[j] for i, j in self.edges))

    def winding(self, colors):
        if not self.check(colors):
            raise ValueError("improper coloring")
        p = [0] * self.n
        for i in sorted(range(self.n), key=self.depth.__getitem__):
            for j in self.nb[i]:
                if self.depth[i] < self.depth[j] and (min(i, j), max(i, j)) in self.tree:
                    p[j] = p[i] + centered(colors[j] - colors[i], 3)
        return tuple((p[i] - p[j] + centered(colors[j] - colors[i], 3)) // 3
                     for i, j in self.chords)

    def realize(self, w):
        """Integer windings only. Shortest-path potentials with one root per component."""
        if tuple(x % 2 for x in w) != self.base:
            return None
        d = [None] * self.n
        for i in self.roots:
            d[i] = 0
        for _ in range(self.n):
            old = d.copy()
            for i in range(self.n):
                if old[i] is not None:
                    for j in self.nb[i]:
                        t = old[i] + 1 - 3 * self.value(w, i, j)
                        if d[j] is None or t < d[j]:
                            d[j] = t
            if old == d:
                break
        else:
            if self.n:
                return None
        colors = tuple(t % 3 for t in d)
        assert self.winding(colors) == tuple(w)
        return colors

    def violation(self, w, modulus, limit=None):
        """Shortest paths per (endpoint, residue, length parity) for each start."""
        if modulus < 2 or modulus % 2 or len(w) != self.r:
            raise ValueError("expected even modulus and one entry per chord")
        cap = self.n if limit is None else min(self.n, limit)
        for start in range(self.n):
            src = start, 0, 0
            pred = {src: None}
            q = deque([(src, 0)])
            while q:
                state, length = q.popleft()
                i, s, b = state
                if i == start and not allowed(length, s, modulus):
                    path = []
                    while state is not None:
                        path.append(state[0])
                        state = pred[state]
                    return tuple(reversed(path))
                if length < cap:
                    for j in self.nb[i]:
                        nxt = j, (s + self.value(w, i, j)) % modulus, 1 - b
                        if nxt not in pred:
                            pred[nxt] = state
                            q.append((nxt, length + 1))
        return None


def child(u, M, z):
    return tuple(t + M * (z >> i & 1) for i, t in enumerate(u))


class Space(NamedTuple):
    origin: int
    basis: tuple

    def points(self):
        for s in range(1 << len(self.basis)):
            x = self.origin
            for i, b in enumerate(self.basis):
                if s >> i & 1:
                    x ^= b
            yield x


def affine(n, rows):
    a = lift(rows)
    return None if a is None else Space(a, tuple(kernel(n, [r for r, _ in rows])))


def dot(a, u):
    return sum(x * y for x, y in zip(a, u))


def odd(a):
    return sum((v % 2) << i for i, v in enumerate(a))


class Failure(NamedTuple):
    walks: tuple
    equations: tuple  # all parameter bits satisfying these equations also fail


def obstruction(g, u, M, rows, walks):
    """A dependent inconsistent subset and a reusable flat of sibling parents."""
    pivots = {}
    for i, (a, _) in enumerate(rows):
        row, mask = insert(a, 1 << i, pivots)
        if not row:
            break
    support = tuple(w for i, w in enumerate(walks) if mask >> i & 1)
    vectors = [g.row(w) for w in support]
    total = [sum(col) for col in zip(*vectors)]
    assert all(t % 2 == 0 for t in total)
    d = tuple(t // 2 for t in total)
    bits = sum((x // (M // 2)) << i for i, x in enumerate(u))
    tests = tuple(sorted({odd(a) for a in [*vectors, d]} - {0}))
    return Failure(support, tuple((a, parity(a & bits)) for a in tests))


def extensions(g, u, M):
    """All immediate children of an admissible parent, or a checked obstruction."""
    if M < 2 or M % 2 or any(not 0 <= x < M for x in u) or g.violation(u, M):
        raise ValueError("parent must be canonical and admissible")
    rows, walks, calls = [], [], 0
    while (space := affine(g.r, rows)) is not None:
        for direction in (0, *space.basis):
            z = space.origin ^ direction
            calls += 1
            walk = g.violation(child(u, M, z), 2 * M)
            if walk:
                a = odd(g.row(walk))
                rows.append((a, 1 ^ parity(a & z)))
                walks.append(walk)
                break
        else:
            return space, calls
    return obstruction(g, u, M, rows, walks), calls


def check_failure(g, u, M, failure):
    """Recompute forced residues from the walks alone, including the half-sum test."""
    rows, s = [], 0
    for walk in failure.walks:
        if (not walk or walk[0] != walk[-1] or len(walk) > g.n + 1
                or any(not 0 <= i < g.n for i in walk)
                or any(j not in g.nb[i] for i, j in zip(walk, walk[1:]))):
            return False
        a = g.row(walk)
        t = dot(a, u)
        possible = [v for v in (t, t + M) if allowed(len(walk) - 1, v, 2 * M)]
        if len(possible) != 1:
            return False
        rows.append(a)
        s += possible[0]
    sums = [sum(col) for col in zip(*rows)]
    if not rows or any(t % 2 for t in sums):
        return False
    d = tuple(t // 2 for t in sums)
    bits = sum((x // (M // 2)) << i for i, x in enumerate(u))
    tests = set(map(odd, [*rows, d])) - {0}
    return ((2 * dot(d, u) - s) % (2 * M) == M and
            set(failure.equations) == {(a, parity(a & bits)) for a in tests})


def pinned(g):
    return (len(g.roots) == 1 and max(g.depth) <= 2 and
            all(any(g.depth[j] == 1 for j in g.nb[i]) for i in g.nb[0]))


def decode(g, u):
    """On a pinned graph, recover from a mod-4 parent or reject it exactly."""
    if not pinned(g) or tuple(x % 2 for x in u) != g.base:
        raise ValueError("expected pinned graph and parity-compatible vector")
    # A fundamental length-four walk forces zero. All others force a sign.
    w = tuple(centered(x, 4) for x in u)
    if -2 in w:
        return None
    out = [[] for _ in range(g.n)]
    for (i, j), s in zip(g.chords, w):
        if s == 1:
            out[i].append(j)
        if s == -1:
            out[j].append(i)
    h = [0] * g.n
    for i in g.nb[0]:
        h[i] = 1 if out[i] else -1
    pos = {i for i in range(g.n) if g.depth[i] == 2 and
           any(h[j] == 1 for j in g.nb[i])}
    for i in range(g.n):
        if g.depth[i] == 2:
            if any(j in pos or out[j] for j in out[i]):
                h[i] = 2
            elif i not in pos and not out[i]:
                h[i] = -2
    colors = tuple(v % 3 for v in h)
    return colors if g.check(colors) and g.winding(colors) == w else None


def lit_vertex(x):
    return 2 * abs(x) - (x > 0)


def graph_nae(n, triples):
    edges = [(0, i) for i in range(1, 2*n+1)]
    edges.extend((i, i+1) for i in range(1, 2*n+1, 2))
    size = 2*n + 1
    for row in triples:
        if len(row) != 3 or len(set(map(abs, row))) != 3 or any(
                not 1 <= abs(x) <= n for x in row):
            raise ValueError("need three distinct underlying variables")
        for i, x in enumerate(row):
            edges.append((lit_vertex(x), size+i))
            edges.append((size+i, size+(i+1) % 3))
        size += 3
    return Graph(size, edges)


class Compiled(NamedTuple):
    clauses: tuple
    names: tuple
    reference: int
    count: int
    triples: tuple
    graph: Graph

    def recover(self, c):
        if not self.graph.check(c):
            raise ValueError("invalid coloring")
        f = c[lit_vertex(self.reference)]
        assignment = {name: c[lit_vertex(i)] != f for i, name in enumerate(self.names, 1)}
        if not all(any(assignment[abs(x)] == (x > 0) for x in row) for row in self.clauses):
            raise ArithmeticError("invalid signed witness")
        return assignment


def compile_cnf(clauses):
    original = tuple(tuple(c) for c in clauses)
    names = tuple(sorted({abs(x) for c in original for x in c}))
    n, dense = dense_cnf(original)
    n, small = to_three(n, normalize(dense))
    exact = []
    for c in small:
        extra = range(n+1, n+4-len(c))
        n += len(extra)
        for signs in product((-1, 1), repeat=len(extra)):
            exact.append(tuple(c) + tuple(s*j for s, j in zip(signs, extra)))
    f = n = n+1
    triples = []
    for a, b, c in exact:
        n += 1
        triples.extend(((a, b, n), (-n, c, f)))
    return Compiled(original, names, f, n, tuple(triples), graph_nae(n, triples))


def solve_by_parents(clauses):
    """Complete exponential control. Only parent choices branch. No external solver."""
    instance = compile_cnf(clauses)
    g = instance.graph
    for z in range(1 << (g.r-1)):  # fix the first orientation by global reversal
        colors = decode(g, child(g.base, 2, z << 1))
        if colors is not None:
            return instance.recover(colors)
    return None


def subdivide(g, t):
    """Replace every edge by t edges and give the map to new BFS coordinates."""
    if t < 1:
        raise ValueError("positive subdivision factor required")
    edges, n, paths = [], g.n, {}
    for i, j in g.edges:
        p = (i, *range(n, n+t-1), j)
        n += t - 1
        paths[i, j] = p
        edges.extend(zip(p, p[1:]))
    big = Graph(n, edges)
    # Transfer signed chord values into the new BFS coordinates by integrating
    # on the new forest. The prescribed cochain is supported on first segments.
    def transfer(w):
        values = {(p[0], p[1]): t*x for e, x in zip(g.chords, w)
                  for p in [paths[e]]}

        def step(i, j):
            return values.get((i, j), 0) - values.get((j, i), 0)

        pot = [0] * n
        for i in sorted(range(n), key=big.depth.__getitem__):
            for j in big.nb[i]:
                if big.depth[i] < big.depth[j] and (min(i, j), max(i, j)) in big.tree:
                    pot[j] = pot[i] + step(i, j)
        return tuple(pot[i] + step(i, j) - pot[j] for i, j in big.chords)

    return big, transfer


def forbidden(g):
    """Polynomial list of all five local obstruction types, up to reversal.

    A signed literal names traversal of a same-layer chord in the positive
    direction. NAE excludes both orientations of an offending walk.
    Non-tree cross edges must separately be set to zero.
    """
    if not pinned(g):
        raise ValueError("requires pinned graph")
    same = [[j for j in row if g.depth[j] == g.depth[i]] for i, row in enumerate(g.nb)]
    inner = [[j for j in row if g.depth[j] == 1] for row in g.nb]
    cuts = set()

    def add(*arcs):
        lits = {(1 if i < j else -1) * (1 + g.index[min(i, j), max(i, j)])
                for i, j in arcs}
        if not any(-x in lits for x in lits):
            sign = 1 if min(lits, key=abs) > 0 else -1
            cuts.add(tuple(sorted((x*sign for x in lits), key=abs)))

    for b in g.nb[0]:
        for a in same[b]:
            for c in same[b]:
                add((a, b), (b, c))
    for p in range(g.n):
        if g.depth[p] != 2:
            continue
        for q in same[p]:
            for r in same[q]:
                for s in same[r]:
                    add((p, q), (q, r), (r, s))
                for b in inner[p]:
                    for a in same[b]:
                        add((a, b), (p, q), (q, r))  # reverse covers finish
            for b in inner[p]:
                for a in same[b]:
                    for c in inner[q]:
                        for d in same[c]:
                            add((a, b), (p, q), (c, d))
    return tuple(sorted(cuts))


def survives(g, cuts, u):
    return all((v % 4 in (1, 3) if b else v % 4 == 0)
               for b, v in zip(g.base, u)) and all(
        len({(u[abs(x)-1] % 4 == 1) == (x > 0) for x in c}) > 1 for c in cuts)
