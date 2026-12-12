"""Binary Gram obstruction on all signed clause paths for small fields."""
from itertools import combinations, product
import json

from parity_sat import insert


def rank(rows):
    pivots = {}
    for row in rows:
        insert(row, 0, pivots)
    return len(pivots)


def check(poly, n, planted=False):
    m = poly.bit_length()-1
    q = 1 << m
    assert n <= q//2

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            a <<= 1
            if a & q:
                a ^= poly
            b >>= 1
        return c

    inv = {x: next(y for y in range(1, q) if mul(x, y) == 1) for x in range(1, q)}
    slopes = [inv[2*i+1] for i in range(n)]
    h = 1 << (2*m)

    def pack(x, y, b):
        return x | (y << m) | (b << (2*m))

    def pairing(a, b):
        return (mul(a % q, b//q % q) ^ mul(b % q, a//q % q) ^ (a//h & b//h)) & 1

    groups = {}
    for i, a in enumerate(slopes, 1):
        s = mul(a, a)
        groups[i] = [pack(x, mul(x, a), mul(s, x) & 1) for x in range(q)]
        groups[-i] = [pack(x, mul(x, a) ^ (s if b else 0), b)
                      for x in range(q) for b in range(2)]
        assert all(not pairing(u, v) for u in groups[i] for v in groups[-i])
    vectors, used = [0, h], {key: set() for key in groups}
    count = 0
    for triple in combinations(range(1, n+1), 3):
        for signs in product([1, -1], repeat=3):
            if planted and signs == (-1, -1, -1):
                continue
            a, b, c = [x*y for x, y in zip(triple, signs)]
            assert rank(groups[a]+groups[b]+groups[c]) == 2*m+1
            end = set(groups[c])
            u, v = next((u, v) for u in groups[a] for v in groups[b] if (h ^ u ^ v) in end)
            if planted and signs == (1, -1, -1):
                assert u == 0
            vectors.extend([u, u ^ v])
            used[a].add(u)
            used[b].add(v)
            used[c].add(h ^ u ^ v)
            count += 1
    assert all(pairing(a, h) == pairing(a, a) for a in vectors)
    # Compute exact Gram rank from the compression of the vector list to a basis.
    pivots = {}
    for v in vectors:
        insert(v, 0, pivots)
    basis = [v for v, _ in pivots.values()]
    matrix = [sum(pairing(v, u) << j for j, u in enumerate(basis)) for v in basis]
    r = rank(matrix)
    assert r <= 2*m+1 and pairing(h, h) == 1
    assert all(not pairing(u, v) for j in range(1, n+1) for u in used[j] for v in used[-j])
    result = dict(names=n, clauses=count, vertices=len(vectors), rank=r, bound=2*m+1)
    if planted and n == 3:
        triples = list(product([1, -1], repeat=3))[:-1]
        solutions = [x for x in product([1, -1], repeat=3)
                     if all(any(v == s for v, s in zip(x, clause)) for clause in triples)]
        assert solutions == [(1, 1, 1)]
        space = {0}
        for v in vectors:
            col = sum(pairing(v, u) << j for j, u in enumerate(vectors))
            space |= {a ^ col for a in space}
        assert len(space) == 1 << r
        for cut in space:
            if cut & 3 != 2:
                continue
            requests = set()
            for i, signs in enumerate(triples):
                path = [0, 2+2*i, 3+2*i, 1]
                for j, sign in enumerate(signs):
                    if (cut >> path[j] ^ cut >> path[j+1]) & 1:
                        requests.add(sign*(j+1))
            assert any(-x in requests for x in requests)
        result.update(solutions=len(solutions), searched=len(space), compatible=0)
    return result


if __name__ == "__main__":
    params = [(11, 3), (11, 4), (19, 8), (37, 16)]
    print(json.dumps(dict(full=[check(p, n) for p, n in params],
                          planted=[check(p, n, True) for p, n in params]), indent=2))
