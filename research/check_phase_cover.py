"""Reference tests. Enumeration and explicit vectors occur only in this replay."""
import json
from fractions import Fraction
from itertools import combinations, product
from random import Random

from hidden_edges import hidden
from phase_cover import (ONE, ZERO, certificate, consequences, energy, fit, forbidden,
                         greedy, moment, outside_ones, packing, synthesize, valid)
from norm_contraction import _span
from quadratic_witness import small_masks


def inside(x, f):
    return all((x & a).bit_count() % 2 == b for a, b in f)


def sign(x, p):
    return (-1)**sum(x & a == a for a in p)


def explicit(x, columns):
    return sum(c*sign(x, p) for c, (f, p) in columns if inside(x, f))


def gram_trials():
    rng = Random(30456)
    checks = 0
    for n in range(1, 7):
        universe = range(1 << n)
        mon = list(small_masks(n, 2))
        for _ in range(8):
            cols = []
            for _ in range(6):
                f = tuple((rng.getrandbits(n), rng.randrange(2)) for _ in range(rng.randrange(4)))
                p = frozenset(a for a in mon if rng.randrange(3) == 0)
                cols.append((f, p))
                assert moment(n, f, p) == sum(sign(x, p) for x in universe if inside(x, f))
            r, basis, error, bits = fit(n, cols+cols[:2])
            values = [explicit(x, r) for x in universe]
            assert sum(z*z for z in values) == error
            for f, p in cols:
                assert sum(v*sign(x, p) for x, v in enumerate(values) if inside(x, f)) == 0
            for k in range(n+1):
                actual = [Fraction(0)] * (1 << k)
                for x, v in enumerate(values):
                    actual[x % (1 << k)] += v*v
                for w, total in enumerate(actual):
                    prefix = tuple((1 << j, w >> j & 1) for j in range(k))
                    assert total == energy(n, r, prefix)
                    checks += 1
    return dict(fits=48, prefixes=checks)


def learn():
    rng = Random(867)
    for n in range(1, 7):
        mon = list(small_masks(n, 2))
        for _ in range(10):
            # Disjoint slices in random affine coordinates.
            basis = []
            while len(basis) < n:
                basis = _span(basis+[rng.getrandbits(n)])
            flats = [tuple(zip(basis, row)) for row in product(range(2), repeat=min(n, 3))
                     if rng.randrange(3)]
            cells = packing(n, flats, [(i, ()) for i in range(len(flats))])
            laws, samples = consequences(n, cells)
            pts = [x for x in range(1 << n) if valid(x, flats)]
            assert all(sign(x, p) == 1 for p in laws for x in pts)
            assert set(samples) <= set(pts)
            def rank(xs):
                return len(_span(sum(1 << j for j, a in enumerate(mon) if x & a == a)
                                 for x in xs))
            assert rank(pts) == rank(samples) == len(samples) == len(mon)-len(laws)
    # Cubic Tseitin equations on K4. Each vertex packing is a small partition.
    edges = list(combinations(range(4), 2))
    flats, groups = [], []
    for v in range(4):
        scope = [1 << i for i, e in enumerate(edges) if v in e]
        group = []
        for word in product(range(2), repeat=3):
            if sum(word) % 2 != int(v == 0):
                group.append((len(flats), ()))
                flats.append(tuple(zip(scope, word)))
        groups.append(group)
    proof = synthesize(6, flats, groups)
    assert proof
    cols = certificate(6, flats, proof)
    assert all(explicit(x, cols) == 1 for x in range(64))
    for bad in [groups[0]*2]:
        try:
            packing(6, flats, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("overlap accepted")
    try:
        certificate(6, flats, [(groups[0], ONE)])
    except ValueError:
        pass
    else:
        raise AssertionError("false implication accepted")
    return dict(packing_trials=60, k4_terms=len(cols))


def projections():
    out = []
    for k in (2, 6, 13, 24):
        n = k+1
        old = [(tuple((1 << j, int(i == j)) for j in range(i+1)), ZERO) for i in range(k)]
        halves = [(((1 << k, b),), ZERO) for b in range(2)]
        R = fit(n, old)[2]
        single = fit(n, old+halves[:1])[2]
        both = fit(n, old+halves)[2]
        assert (R-single)/R == Fraction(1, 1+(1 << k)) and both == 0
        out.append([k, str((R-single)/R)])
    return out


def stress():
    rng = Random(998)
    out = {}
    for batch in (1, 2):
        cases = {"SAT": 0, "UNSAT": 0, "OPEN": 0}
        budget = bits = rank = 0
        rng.seed(998)
        examples = [(3, [(a, b, c) for a in (-1, 1) for b in (-2, 2) for c in (-3, 3)])]
        examples.append((6, [(1, 2), (3, 4), (5, 6)]+[
            (-i, -j) for i, j in combinations(range(1, 7), 2) if (i-j) % 2 == 0]))
        for _ in range(40):
            n = rng.randrange(2, 6)
            examples.append((n, [tuple(rng.choice((1, -1))*v for v in
                rng.sample(range(1, n+1), rng.randint(1, min(n, 3))))
                for _ in range(rng.randrange(1, 8))]))
        for n, clauses in examples:
            def ok(x):
                return all(any((x >> (abs(a)-1)) % 2 == int(a > 0) for a in c) for c in clauses)
            status, x, log = greedy(n, forbidden(n, clauses), 6, batch)
            cases[status] += 1
            if status == "SAT":
                assert ok(x)
            if status == "UNSAT":
                assert not any(ok(x) for x in range(1 << n))
            bits = max(bits, *(r["bits"] for r in log))
            rank = max(rank, log[-1]["rank"])
            budget += sum(r["tested"] for r in log)
        out[str(batch)] = dict(cases=cases, fits=budget, bits=bits, rank=rank)
    return out


def hidden_trials():
    rng = Random(827)
    result = []
    for vcount, edges in [(2, [(0, 1)]*3), (4, list(combinations(range(4), 2))),
                          (8, [(u, u ^ b) for b in (1, 2, 4) for u in range(8) if not u & b])]:
        n, cnf, records, extend, model = hidden(vcount, edges, 1)
        assert model is None and max(map(len, cnf)) == 3
        flats = forbidden(n, cnf)
        cols = certificate(n, flats, records)
        assert len(cols) == 1826*vcount
        for it in range(40):
            a = [rng.randrange(4) for _ in edges]
            p, q = rng.getrandbits(4*len(edges)), rng.getrandbits(4*len(edges))
            assert extend(a, p ^ q) == extend(a, p) ^ extend(a, q) ^ extend(a, 0)
            x = extend(a, p) if it % 2 else rng.getrandbits(n)
            assert explicit(x, cols) == 1
            assert not valid(x, flats)
        n2, signed, _, _, x = hidden(vcount, edges, 3)
        assert x is not None and all(any((x >> (abs(i)-1)) % 2 == (i > 0)
                                        for i in clause) for clause in signed)
        result.append(dict(vertices=vcount, variables=n, clauses=len(cnf), terms=len(cols)))
    return result


if __name__ == "__main__":
    print(json.dumps(dict(gram=gram_trials(), packing=learn(), hidden=hidden_trials(),
                          gains=projections(), greedy=stress()), sort_keys=True, indent=2))
