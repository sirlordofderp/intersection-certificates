"""Small exact span comparisons, plus actual square-filled graphs."""
import json
from itertools import combinations

from parity_sat import lift, parity
from winding import Graph, child, graph_nae
from winding_program import Program, rejection_rows


def upper(g):
    rows = list(rejection_rows(g))
    t = 1 << g.r
    failed = 0
    for z in range(t):
        span = {0}
        for (mask, bits), v in rows:
            if z & mask == bits:
                span |= {x ^ v for x in span}
        u = child(g.base, 2, z)
        dead = all(g.violation(child(u, 4, x), 8) for x in range(t))
        assert (t in span) == dead
        failed += dead
    return dict(rows=len(rows), parents=t, failures=failed)


def lower(n, rows):
    p = Program(n, rows)
    g = p.graph
    dead = 0
    table = []
    for bits in range(1 << len(rows)):
        off = {i for i in range(len(rows)) if bits >> i & 1}
        which = [row for i, row in enumerate(rows) if i not in off]
        models = [x for x in range(1 << n) if all(parity(x & a) == b for a, b in which)]
        assert (lift(which) is not None) == bool(models)
        parent = p.coordinates(off)
        table.append(parent)
        assert tuple(v % 2 for v in parent) == g.base
        assert not g.violation(parent, 4, 4)
        assert p.necessary(parent) == bool(models)
        if models:
            w = p.coordinates(off, models[0])
            assert tuple(v % 4 for v in w) == parent
            assert not g.violation(w, 8, 10)
        else:
            dead += 1
    for i, u in enumerate(table):
        for j, v in enumerate(table):
            assert all((a+b-c-d) % 4 == 0 for a, b, c, d in
                       zip(u, v, table[i ^ j], table[0]))
    return dict(vertices=g.n, rank=g.r, parents=len(table), failures=dead)


def repaired(n, rows):
    p = Program(n, rows, exact=True)
    tested = yes = witnesses = 0
    for bits in range(1 << len(rows)):
        off = {i for i in range(len(rows)) if bits >> i & 1}
        u = p.coordinates(off)
        live = False
        for x in range(1 << n):
            tested += 1
            ok = all(i in off or parity(x & a) == b for i, (a, b) in enumerate(rows))
            try:
                colors = p.coloring(off, x)
            except ValueError:
                assert not ok
                continue
            assert ok and p.graph.check(colors)
            assert tuple(w % 4 for w in p.graph.winding(colors)) == u
            live = True
            witnesses += 1
        yes += live
    return dict(vertices=p.graph.n, assignments=tested, live_parents=yes, colorings=witnesses)


if __name__ == "__main__":
    graphs = [Graph(4, combinations(range(4), 2)), graph_nae(3, [(1, 2, 3)]),
              Graph(7, [(i, (i+1) % 7) for i in range(7)] + [(0, 3), (1, 5)])]
    print(json.dumps(dict(to_program=[upper(g) for g in graphs],
                          to_graph=[lower(0, [(0, 1)]),
                                    lower(2, [(1, 0), (2, 0), (3, 1)]),
                                    lower(3, [(7, 1), (7, 0)])],
                          exact=[repaired(2, [(1, 1), (2, 1), (3, 0)]),
                                 repaired(2, [(1, 1), (2, 1), (3, 1)]),
                                 repaired(4, [(15, 1)])]), indent=2))
