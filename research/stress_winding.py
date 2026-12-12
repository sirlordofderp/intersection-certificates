"""Optional coordinate and SAT-to-program cross-checks for the winding notes."""
from itertools import combinations, product
import json
from random import Random

from check_winding import cycles, actual, next_check, good
from winding import Graph, Space, extensions, check_failure, affine, child, subdivide
from winding_program import Program


def four_paths():
    # An intact path and one hole on each other path describe every tree.
    # Reducing orientations to chord signs is valid since forest labels vanish.
    lengths = [3, 4, 3, 4]
    paths, edges, n = [], [], 2
    for length in lengths:
        path = [0, *range(n, n + length-1), 1]
        n += length-1
        paths.append(list(zip(path, path[1:])))
        edges.extend(paths[-1])
    g = Graph(n, edges)
    count, failures = 0, 0
    for intact in range(4):
        indices = [j for j in range(4) if j != intact]
        for holes in product(*(paths[j] for j in indices)):
            g.chords = [(min(i, j), max(i, j)) for i, j in holes]
            g.tree = set(g.edges) - set(g.chords)
            g.index = {e: i for i, e in enumerate(g.chords)}
            g.base = tuple((lengths[j]+lengths[intact]) % 2 for j in indices)
            count += 1
            for a, b, c in product((1, 3), (0, 2), (1, 3)):
                labels = [0, a, b, c]
                physical = tuple(((labels[j]-labels[intact])*(1 if u < v else -1)) % 4
                                 for j, (u, v) in zip(indices, holes))
                result, _ = extensions(g, physical, 4)
                dead = len(set(labels)) == 4
                assert isinstance(result, Space) != dead
                if dead:
                    assert check_failure(g, physical, 4, result)
                    failures += 1
    scaled, transfer = subdivide(g, 2)
    # Use a fresh BFS tree on the scaled graph.
    deaths = 0
    for a, b, c in product((1, 3), (0, 2), (1, 3)):
        labels = [0, a, b, c]
        physical = tuple(((labels[j]-labels[intact])*(1 if u < v else -1)) % 4
                         for j, (u, v) in zip(indices, holes))
        parent = tuple(x % 8 for x in transfer(physical))
        block, _ = extensions(scaled, parent, 8)
        assert isinstance(block, Space) == (len(set(labels)) < 4)
        if not isinstance(block, Space):
            assert check_failure(scaled, parent, 8, block)
            deaths += 1
    return dict(forests=count, parents=8*count, failures=failures, dead_mod_eight=deaths)


def random_graphs():
    rng = Random(7776)
    counts = dict(graphs=0, parents4=0, dead4=0, siblings=0, parents8=0)
    for n in range(6, 15):
        for _ in range(18):
            edges = [(rng.randrange(j), j) for j in range(1, n)]
            edges += rng.sample(sorted(set(combinations(range(n), 2))-set(edges)), rng.randrange(2, 5))
            g = Graph(n, edges)
            counts["graphs"] += 1
            rows = cycles(g)
            parents, _ = next_check(g, rows, g.base, 2)
            found = set()
            for bit in parents:
                u = child(g.base, 2, bit)
                counts["parents4"] += 1
                zs, fail = next_check(g, rows, u, 4)
                if fail:
                    counts["dead4"] += 1
                    for other in affine(g.r, fail.equations).points():
                        if other in parents:
                            counts["siblings"] += other != bit
                            v = child(g.base, 2, other)
                            assert not any(good(rows, child(v, 4, q), 8) for q in range(1 << g.r))
                for z in zs:
                    v = child(u, 4, z)
                    counts["parents8"] += 1
                    choices, _ = next_check(g, rows, v, 8)
                    for j in choices:
                        w = tuple((x+8) % 16-8 for x in child(v, 8, j))
                        if g.realize(w) is not None:
                            found.add(w)
            if n < 9:
                assert found == actual(g)
    return counts


def end_to_end(formula):
    # Edge-incidence span program. Control edge by literal falsity.
    n, rows, labels = 2, [(3, 1)], [None]
    for clause in formula:
        i = 0
        for k, lit in enumerate(clause):
            j = 1 if k+1 == len(clause) else n
            n += j == n
            rows.append(((1 << i) | (1 << j), 0))
            labels.append(lit)
            i = j
        if not clause:
            rows.append((3, 0))
            labels.append(None)
    p = Program(n, rows, exact=True)
    names = sorted({abs(x) for c in formula for x in c})
    yes = no = 0
    for vals in product([0, 1], repeat=len(names)):
        choice = dict(zip(names, vals))
        ok = all(any(choice[abs(x)] == (x > 0) for x in c) for c in formula)
        off = {i for i, x in enumerate(labels) if x and choice[abs(x)] == (x > 0)}
        cuts = [s for s in range(1 << n) if all(i in off or (a&s).bit_count()%2 == b
                                                for i, (a, b) in enumerate(rows))]
        assert bool(cuts) == ok
        if ok:
            colors = p.coloring(off, cuts[0])
            assert p.graph.check(colors)
            parent = p.coordinates(off)
            assert tuple(v % 4 for v in p.graph.winding(colors)) == parent
            yes += 1
        else:
            no += 1
    return dict(vertices=p.graph.n, positive=yes, negative=no)


if __name__ == "__main__":
    print(json.dumps(dict(paths=four_paths(), random=random_graphs(),
                          signed=[end_to_end(f) for f in
                                  ([], [()], [(1,), (-1,)], [(1, -2, 3), (-1, 2), (-3,)])]),
                     indent=2))
