"""Integer lattice comparisons against all minors, independent of field elimination."""
from functools import lru_cache
from itertools import combinations, product
import json
from random import Random

from principal_lattice import (integer_generators, principal_nonzero, avoiding_basis,
                               actual_generators, representative_bases)


def hermite(rows, n):
    # Euclidean unimodular row operations, then reduce above each pivot.
    a = [list(x) for x in rows if any(x)]
    i = 0
    for j in range(n):
        while True:
            candidates = [(abs(row[j]), k) for k, row in enumerate(a) if k >= i and row[j]]
            if not candidates:
                break
            _, k = min(candidates)
            a[i], a[k] = a[k], a[i]
            if a[i][j] < 0:
                a[i] = [-x for x in a[i]]
            for k, row in enumerate(a):
                if k != i and row[j]:
                    q = row[j] // a[i][j]
                    a[k] = [x-q*y for x, y in zip(row, a[i])]
            if not any(row[j] for row in a[i+1:]):
                i += 1
                break
    return a[:i]


def determinant(matrix, p):
    @lru_cache(None)
    def det(rows, cols):
        if not rows:
            return 1
        value = 0
        for i, j in enumerate(cols):
            x = matrix[rows[0]][j]
            if x:
                y = det(rows[1:], cols[:i]+cols[i+1:])
                if p == 4:
                    # Multiply polynomials modulo t^2+t+1.
                    z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
                    value ^= z ^ (7 if z & 4 else 0)
                else:
                    value = (value + (-1)**i*x*y) % p
        return value
    return det


def subsets(n):
    for k in range(n+1):
        yield from combinations(range(n), k)


def check(a, p, rng):
    n = len(a)
    det = determinant(a, p)
    good = [s for s in subsets(n) if det(s, s)]
    exact = [[int(i in s) for i in range(n)] for s in good]
    predicted = integer_generators(a, p)
    assert hermite(exact, n) == hermite(predicted, n), (p, a, good, predicted)
    if rng is None:
        return
    reps = actual_generators(a, p)
    assert all(tuple(s) in good for s in reps)
    assert hermite([[int(i in s) for i in range(n)] for s in reps], n) == hermite(exact, n)
    labels = [rng.randint(-6, 6) for _ in range(n)]
    mod = rng.choice((0, 2, 3, 4, 6, 8, 16))
    valid = [s for s in good if nonzero(sum(labels[i] for i in s), mod)]
    ans = principal_nonzero(a, labels, mod, p)
    assert (ans is not None and tuple(ans) in valid) if valid else ans is None


def nonzero(x, mod):
    return (x % mod if mod else x) != 0


def basis_test(rng, p):
    n = rng.randrange(1, 9)
    r = rng.randint(0, min(n, 5))
    labels = [rng.randint(-7, 7) for _ in range(n)]
    modulus = rng.choice((0, 2, 3, 4, 8, 10))
    mats = [[[rng.randrange(p) for _ in range(n)] for _ in range(r)] for j in range(2)]
    common = None
    for a in mats:
        d = determinant(a, p)
        for k in range(r, -1, -1):
            possible = {c for c in combinations(range(n), k)
                        if any(d(t, c) for t in combinations(range(r), k))}
            if possible:
                common = possible if common is None else common & possible
                break
    forbidden = (sum(labels[i] for i in min(common)) if common and rng.randrange(2)
                 else rng.randint(-2, 2))
    good = [s for s in common if nonzero(sum(labels[i] for i in s)-forbidden, modulus)]
    ans = avoiding_basis(*mats, labels, forbidden, modulus, p)
    assert (ans is not None and tuple(ans) in good) if good else ans is None
    reps = representative_bases(*mats, n, p)
    assert bool(common) == bool(reps) and all(tuple(s) in common for s in reps)
    if reps:
        def differences(family):
            return hermite([[int(i in s)-int(i in reps[0]) for i in range(n)]
                            for s in family], n)
        assert differences(reps) == differences(common)
        assert bool(good) == any(tuple(s) in good for s in reps)
    return int(bool(good))


def main():
    rng = Random(3351)
    reports = []
    triangle = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    assert len(actual_generators(triangle, 3)) == 4
    assert len(actual_generators(triangle, 2)) == 3
    for p in (2, 3, 4, 5, 7):
        n = 3 if p <= 3 else 2
        for word in product(range(p), repeat=n*n):
            check([word[i:i+n] for i in range(0, n*n, n)], p, None)
        # Include deliberate cuts and row-scaled alternating matrices.
        for k in range(360):
            n = rng.randrange(4, 9)
            f = lambda: rng.randrange(p) if rng.randrange(3) else 0
            a = [[f() for _ in range(n)] for _ in range(n)]
            if k % 3 == 0:
                t = rng.randrange(2, n-1)
                row, col = [f() for _ in range(n)], [f() for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        if (i < t) != (j < t):
                            a[i][j] = row[j] if col[i] else 0
            if k % 3 == 1:
                for i in range(n):
                    a[i][i] = 0
                    for j in range(i):
                        a[i][j] = a[j][i] if p == 4 else (-a[j][i]) % p
                if p != 4:
                    for i in range(n):
                        d = rng.randrange(1, p)
                        a[i] = [(x*d) % p for x in a[i]]
            check(a, p, rng)
        successes = sum(basis_test(rng, p) for _ in range(500))
        reports.append(dict(field=p, exhaustive_order=3 if p <= 3 else 2,
                            all_matrices=p**(9 if p <= 3 else 4), seeded=360,
                            basis_trials=500, basis_found=successes))
    print(json.dumps(dict(fields=reports, genuine_principal_families=1800,
                          genuine_common_basis_families=2500, triangle_over_three=4,
                          triangle_over_two=3), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
