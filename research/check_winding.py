"""Independent finite checks for the cycle-winding construction."""
import json
from itertools import combinations, permutations, product
from random import Random

from winding import (Graph, Space, affine, check_failure, child, compile_cnf,
                     decode, dot, extensions, forbidden, graph_nae, lit_vertex,
                     pinned, solve_by_parents, subdivide, survives)


def cycles(g):
    # Generate both orientations but start at the smallest vertex.
    def visit(path):
        for j in g.nb[path[-1]]:
            if j == path[0] and len(path) >= 3:
                yield len(path), g.row(path + [j])
            elif j > path[0] and j not in path:
                yield from visit(path + [j])
    return list({row for i in range(g.n) for row in visit([i])})


def good(rows, w, m, cap=None):
    return all(any((dot(a, w) - x) % m == 0 for x in range(-l, l+1, 2)
                   if 3 * abs(x) <= l)
               for l, a in rows if cap is None or l <= cap)


def actual(g):
    return {g.winding(c) for c in product(range(3), repeat=g.n)
            if all(c[r] == 0 for r in g.roots) and g.check(c)}


def pinned_check(g, windings):
    cuts = forbidden(g)
    live = {tuple(x % 4 for x in w) for w in windings}
    for z in range(1 << g.r):
        u = child(g.base, 2, z)
        c = decode(g, u)
        assert survives(g, cuts, u) == (c is not None) == (u in live)
        if c is not None:
            assert tuple(x % 4 for x in g.winding(c)) == u
    return 1 << g.r


def next_check(g, rows, u, M):
    space, calls = extensions(g, u, M)
    assert calls <= (g.r + 1)**2
    expected = {z for z in range(1 << g.r) if good(rows, child(u, M, z), 2*M)}
    if isinstance(space, Space):
        assert set(space.points()) == expected and len(expected) == 2**len(space.basis)
        return expected, None
    assert not expected and check_failure(g, u, M, space)
    return expected, space


def graph_checks():
    counts = dict(graphs=0, pinned=0, parents=0, cuts_checked=0, failures=0,
                  siblings_excluded=0, exact_windings=0)
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            g = Graph(n, [e for i, e in enumerate(edges) if mask >> i & 1])
            counts["graphs"] += 1
            rows, windings = cycles(g), actual(g)
            for w in windings:
                assert g.check(g.realize(w))
            if pinned(g):
                counts["pinned"] += 1
                counts["cuts_checked"] += pinned_check(g, windings)
            parents, _ = next_check(g, rows, g.base, 2)
            found = set()
            for bits in parents:
                u = child(g.base, 2, bits)
                counts["parents"] += 1
                children, failure = next_check(g, rows, u, 4)
                if failure:
                    counts["failures"] += 1
                    for z in affine(g.r, failure.equations).points():
                        if z in parents:
                            counts["siblings_excluded"] += z != bits
                            v = child(g.base, 2, z)
                            assert not any(good(rows, child(v, 4, d), 8)
                                           for d in range(1 << g.r))
                for z in children:
                    w = tuple((x+4) % 8 - 4 for x in child(u, 4, z))
                    assert g.check(g.realize(w))
                    found.add(w)
            assert found == windings
            counts["exact_windings"] += len(found)
    return counts


def four_paths():
    edges, paths, n = [], [], 2
    for length in [3, 4, 3, 4]:
        p = (0, *range(n, n+length-1), 1)
        n += length-1
        paths.append(p)
        edges.extend(zip(p, p[1:]))
    g = Graph(n, edges)
    rows = cycles(g)
    parents, _ = next_check(g, rows, g.base, 2)
    bad = []
    for b in sorted(parents):
        u = child(g.base, 2, b)
        zs, failure = next_check(g, rows, u, 4)
        if failure:
            bad.append([dot(g.row(p), u) % 4 for p in paths])
        for z in zs:
            w = tuple((x+4) % 8 - 4 for x in child(u, 4, z))
            assert g.check(g.realize(w))
    assert sorted(bad) == [[0, 1, 2, 3], [0, 3, 2, 1]]
    return dict(parents=len(parents), dead=sorted(bad))


def larger():
    rng = Random(83425)
    checks = 0
    for _ in range(80):
        edges = [(0, i) for i in range(1, 5)] + [(1, 2), (3, 4)]
        edges += [(rng.randrange(1, 5), d) for d in range(5, 9)]
        extra = sorted(set(combinations(range(1, 9), 2)) - set(edges))
        edges += rng.sample(extra, rng.randrange(2, 8))
        g = Graph(9, edges)
        checks += pinned_check(g, actual(g))
    # Seven is necessary on this graph. Find a missed vector by enumeration.
    g = graph_nae(3, [(1, 2, 3)])
    rows = cycles(g)
    six, seven = set(), set()
    for w in product((-1, 1), repeat=g.r):
        if good(rows, w, 8, 6):
            six.add(w)
        if good(rows, w, 8, 7):
            seven.add(w)
    assert seven == actual(g) and six > seven
    checked, sizes = 0, []
    for z in range(1 << g.r):
        u = child(g.base, 2, z)
        children, failure = next_check(g, rows, u, 4)
        assert bool(children) == (decode(g, u) is not None)
        if failure:
            excluded = set(affine(g.r, failure.equations).points())
            excluded |= {b ^ ((1 << g.r)-1) for b in excluded}
            assert z in excluded
            assert all(decode(g, child(g.base, 2, b)) is None for b in excluded)
            checked += 1
            sizes.append(len(excluded))
    return dict(random_graphs=80, parents=checks, length_six=len(six),
                length_seven=len(seven), missed=list(min(six-seven)),
                certificates=checked, with_reversal=[min(sizes), max(sizes)])


def scaled():
    sat = [(1, 2, 3)]
    unsat = [(1, a, b) for a in (-2, 2) for b in (-3, 3)]
    counts = {}
    for name, triples in [("yes", sat), ("no", unsat)]:
        g = graph_nae(3, triples)
        rows = forbidden(g)
        survivors = [z for z in range(1 << g.r) if survives(g, rows, child(g.base, 2, z))]
        assert len(survivors) == (12 if name == "yes" else 0)
        counts[name] = dict(rank=g.r, survivors=len(survivors))
        for t in [2, 4, 8]:
            big, transfer = subdivide(g, t)
            assert big.check([d % 2 for d in big.depth])
            u = tuple(x % (2*t) for x in transfer(g.base))
            space, _ = extensions(big, u, 2*t)
            assert isinstance(space, Space) and len(space.basis) == g.r
            for z in (range(64) if name == "yes" else (0, 1, 31, 87, 995, 28000)):
                parent = child(g.base, 2, z)
                w = tuple(1 if x == 1 else -1 for x in parent)
                sw = transfer(w)
                assert (big.violation(sw, 8*t) is None) == (z in survivors)
                assert (big.realize(sw) is not None) == (z in survivors)
    return counts


def compile_checks():
    count, accepted = 0, 0
    for formula in [[], [(1, -1)], [(1, 1, 1)], [(-2, 6)],
                    [(1, -3, 6)], [(3, -6, 9, 18)], [(3, -6, 9, 18, 26)],
                    [()], [(1,), (-1,)], [(1, 2, 3), (-1, -2, -3)],
                    [(2**130, -17, 5, 1), (1, -1), (5, 5, -17)]]:
        obj = compile_cnf(formula)
        g = obj.graph
        assert pinned(g) and all(g.base) and g.violation(g.base, 4) is None
        assert all(len(set(g.nb[i]) & set(g.nb[j])) < 2
                   for i, j in combinations(range(g.n), 2))
        models, images = set(), set()
        for bits in product([False, True], repeat=len(obj.names)):
            values = dict(zip(obj.names, bits))
            if all(any(values[abs(x)] == (x > 0) for x in c) for c in formula):
                models.add(bits)
        for bits in product([False, True], repeat=obj.count):
            if bits[obj.reference-1]:
                continue
            count += 1
            if any(len({bits[abs(x)-1] == (x > 0) for x in row}) < 2
                   for row in obj.triples):
                continue
            c = [0]
            for bit in bits:
                c.extend([1, 2] if bit else [2, 1])
            for row in obj.triples:
                c.extend(next(perm for perm in permutations(range(3))
                              if all(y != c[lit_vertex(x)] for x, y in zip(row, perm))))
            assert g.check(c)
            w = g.winding(c)
            colors = decode(g, tuple(x % 4 for x in w))
            witness = obj.recover(colors)
            images.add(tuple(witness[x] for x in obj.names))
            accepted += 1
        assert models == images
        if g.r <= 11:
            assert (solve_by_parents(formula) is not None) == bool(models)
    return dict(checked=count, recovered=accepted)


if __name__ == "__main__":
    print(json.dumps(dict(four_paths=four_paths(), small=graph_checks(),
                          larger=larger(), subdivision=scaled(), signed=compile_checks()),
                     indent=2))
