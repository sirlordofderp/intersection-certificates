"""Independent assignment and additive oracles for the signed decomposition."""
import json
from itertools import combinations, product
from random import Random
from block_sum import components, groups, label, solve, sum_solver


def colors(n, edges):
    """Three nonzero labels pi(x,y)=(1+x+xy,1+y) on every vertex and edge."""
    rows = []
    for j, (u, v) in enumerate(edges):
        ids = [u, v, n+j]
        for word in product(range(4), repeat=3):
            a, b, c = [1 ^ ((z & 1)*(1 ^ (z >> 1))) for z in word]
            if a ^ b ^ c:
                rows.append(tuple((2*i+k+1)*(-1 if z >> k & 1 else 1)
                                  for i, z in zip(ids, word) for k in range(2)))
        for word in product(range(2), repeat=3):
            if sum(word) % 2 == 0:
                rows.append(tuple((2*i+2)*(-1 if y else 1) for i, y in zip(ids, word)))
    return 2*(n+len(edges)), rows


def ordinary():
    rng = Random(146)
    checked = opened = 0
    for _ in range(150):
        n = rng.randint(1, 8)
        clauses = [tuple(rng.choice((-1, 1))*rng.randint(1, n)
                         for _ in range(rng.randint(0, 6))) for _ in range(rng.randint(1, 14))]
        tab = groups(n, clauses)
        pieces = components(n, tab)
        base = label(tab, 0)
        models = []
        for x in range(1 << n):
            val = base
            for mask in pieces:
                val ^= label(tab, x & mask) ^ base
            assert val == label(tab, x)
            if all(any((x >> (abs(j)-1)) % 2 == (j > 0) for j in row) for row in clauses):
                models.append(x)
            checked += 1
        for complete in (False, True):
            s, x, _ = solve(n, clauses, complete)
            if s == "OPEN":
                assert not complete
                opened += 1
            else:
                assert s == ("SAT" if models else "UNSAT") and (not models or x in models)
    return dict(tables=150, checked=checked, opened=opened)


def sums():
    rng = Random(443)
    pair = marked = 0
    for _ in range(500):
        d = rng.randrange(1, 7)
        sets = [{rng.getrandbits(d) for _ in range(rng.randint(1, 7))}
                for _ in range(rng.randint(1, 7))]
        t = rng.getrandbits(d)
        seen = {0}
        for s in sets:
            seen = {x ^ y for x in seen for y in s}
        status, word, info = sum_solver(t, sets, True)
        assert (status == "SAT") == (t in seen)
        if word is not None:
            y = t
            for w, choices in zip(word, sets):
                assert w in choices
                y ^= w
            assert y == 0
        pair += bool(info.get("pair_steps"))
        marked += bool(info.get("pruned"))
    # No single-factor period but two equal triangles fill their plane.
    ans = sum_solver(1, [{0, 1, 2}, {0, 1, 2}])
    assert ans[0] == "SAT" and ans[2]["pair_steps"] == 1
    return dict(trials=500, paired=pair, trimmed=marked)


def lifted():
    # Cycle of cubic edge labels. The degree-12 lower bound is a separate
    # asymptotic theorem. This test uses degree two to keep the CNF small.
    n = 40
    out = {}
    for charge in (1, 3):
        clauses = []
        for i in range(n):
            ids = [3*e+j+1 for e in (i, (i+1) % n) for j in range(3)]
            for a, b in product(range(8), repeat=2):
                if ((a == 7) ^ (b == 7)) != bool(charge >> i & 1):
                    clauses.append(tuple(-j if (a+8*b) >> k & 1 else j for k, j in enumerate(ids)))
        status, x, stats = solve(3*n, clauses)
        assert status == ("UNSAT" if charge == 1 else "SAT")
        assert stats["widths"] == [3]*n
        if x is not None:
            assert all(any((x >> (abs(j)-1)) % 2 == (j > 0) for j in row) for row in clauses)
        out[status] = dict(bits=3*n, clauses=len(clauses), steps=stats.get("steps", 0))
    return out


def hard():
    out = []
    for n, edges in [(3, list(combinations(range(3), 2))),
                     (4, list(combinations(range(4), 2))),
                     (8, [(u, u ^ b) for b in (1, 2, 4) for u in range(8) if not u & b])]:
        size, cnf = colors(n, edges)
        result, _, info = solve(size, cnf)
        assert result == "OPEN" and info["budget"] == 3**(size//2)
        assert info["widths"] == [2]*(size//2)
        if n <= 4:
            status, _, _ = solve(size, cnf, True)
            assert status == ("SAT" if n == 3 else "UNSAT")
        out.append(dict(vertices=n, bits=size, budget=info["budget"]))
    return out


if __name__ == "__main__":
    print(json.dumps(dict(ordinary=ordinary(), sums=sums(), lifted=lifted(), hard=hard()),
                     sort_keys=True, indent=2))
