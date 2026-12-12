"""Direct comparison of connectivity, general lift separation and actual colorings."""
from itertools import combinations, product
import json

from winding import Space, check_failure, extensions
from winding_network import Network, clause_paths


def trial(net, off, separated, full=True):
    g = net.graph
    u = net.parent(off)
    assert not g.violation(u, 4)
    if full:
        answer, _ = extensions(g, u, 4)
        assert isinstance(answer, Space) == separated
        if not separated:
            assert check_failure(g, u, 4, answer)
    c = net.recover(off)
    assert (c is not None) == separated
    if c is not None:
        assert tuple(x % 4 for x in g.winding(c)) == u
    return u


def small():
    total, yes = 0, 0
    for n in range(2, 5):
        edges = list(combinations(range(n), 2))
        for pattern in range(1 << len(edges)):
            es = [e for i, e in enumerate(edges) if pattern >> i & 1]
            net = Network(n, es)
            parents = set()
            for mask in range(1 << (n-2)):
                off = {i for i in range(2, n) if mask >> (i-2) & 1}
                # Exhaustively test all separating cuts on the input.
                sep = any(all(i in off or j in off or (s >> i ^ s >> j) & 1 == 0
                              for i, j in es) for s in range(1, 1 << n, 4))
                parents.add(trial(net, off, sep))
                total += 1
                yes += sep
            assert len(parents) == 1 << (n-2)
    return dict(parents=total, lifted=yes, dead=total-yes)


def signed():
    total, yes = 0, 0
    for f in ([], [()], [(1, -2, 3), (-1, 2, 3)], [(4,), (-4,)],
              [(5, 5), (6, -6)], [(1, 2), (-2, 3), (2, -3)]):
        net, controls = clause_paths(f)
        names = sorted(set(map(abs, controls.values())))
        table = []
        for s in product([False, True], repeat=len(names)):
            assignment = dict(zip(names, s))
            ok = all(any(assignment[abs(x)] == (x > 0) for x in c) for c in f)
            off = {i for i, x in controls.items() if assignment[abs(x)] == (x > 0)}
            table.append(trial(net, off, ok))
            yes += ok
            total += 1
        for i, u in enumerate(table):
            for j, v in enumerate(table):
                assert all((a+b-c-d) % 4 == 0 for a, b, c, d in
                           zip(u, v, table[i ^ j], table[0]))
    return dict(assignments=total, lifted=yes)


def both(k):
    # Top branch is a series of diamonds. Bottom branches are parallel
    # two-switch paths. Each branch joins terminals 0 and 1.
    internal = list(range(2, k+1))
    spine = [0, *internal, 1]
    edges = []
    for i in range(k):
        a, b = k+1+4*i, k+2+4*i
        for j in (a, b):
            edges.extend([(spine[i], j), (j, spine[i+1])])
        edges.extend([(0, a+2), (a+2, b+2), (b+2, 1)])
    net = Network(5*k+1, edges)
    outcomes = [0, 0]
    for s in range(1 << (4*k)):
        disconnected = (any(s >> (4*i) & 3 == 3 for i in range(k)) and
                        all(s >> (4*i+2) & 3 != 0 for i in range(k)))
        off = {k+1+j for j in range(4*k) if s >> j & 1}
        trial(net, off, disconnected, full=k == 1 or s in (0, 255))
        outcomes[disconnected] += 1
    assert outcomes[1] == (4**k-3**k)*3**k
    return dict(k=k, vertices=net.graph.n, dead=outcomes[0], live=outcomes[1])


if __name__ == "__main__":
    print(json.dumps(dict(all_through_four=small(), signed=signed(),
                          combined=[both(1), both(2)]), indent=2))
