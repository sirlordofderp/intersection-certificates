"""Independent fiber, field, and polar-matrix checks for high-rank padding."""
from itertools import product
import json

from high_rank_padding import high_rank_padding, padding_value, tower_mul
from quadratic_witness import QuadraticMap, compile_clauses, compose


def check(ok):
    if not ok:
        raise AssertionError("high-rank padding regression")


def rank(rows):
    pivots = [0] * len(rows)
    for a in rows:
        while a:
            i = a.bit_length()-1
            if not pivots[i]:
                pivots[i] = a
                break
            a ^= pivots[i]
    return sum(bool(a) for a in pivots)


def field_checks(s):
    field = range(1 << s)
    check(all(tower_mul(s, x, 1) == x for x in field))
    # Each nonzero multiplier permutes the field.
    for x in field[1:]:
        check(len({tower_mul(s, x, y) for y in field}) == len(field))
    for x, y, z in product(field, repeat=3):
        check(tower_mul(s, x, y ^ z) == tower_mul(s, x, y) ^ tower_mul(s, x, z))
        check(tower_mul(s, tower_mul(s, x, y), z) == tower_mul(s, x, tower_mul(s, y, z)))
    trace_one = 1 << (s-1)
    check(all(tower_mul(s, x, x) ^ x != trace_one for x in field))
    return dict(degree=s, tested_triples=len(field)**3)


def full_pencil(s):
    # Build the pad from the actual interpolated coefficients, independently
    # combine its polar matrices in Gray order and rank every nonzero character.
    zero = QuadraticMap(0, s, 0, [], {})
    F, _ = high_rank_padding(zero, 0, half_degree=s)
    matrices = [[0]*F.n for _ in range(F.m)]
    for (i, j), coefficient in F.pairs.items():
        for k in range(F.m):
            if coefficient >> k & 1:
                matrices[k][i] |= 1 << j
                matrices[k][j] |= 1 << i
    rows, counts = [0]*F.n, {}
    for step in range(1, 1 << F.m):
        change = (step & -step).bit_length()-1
        rows = [a ^ b for a, b in zip(rows, matrices[change])]
        value = rank(rows)
        counts[value] = counts.get(value, 0)+1
        c = step ^ (step >> 1)
        both = bool(c >> s) and bool(c & ((1 << s)-1))
        check(value == 2*s - 2*int(both))
    if s <= 4:
        for z in range(1 << F.n):
            check(F.value(z) == padding_value(s, s, z))
            check((F.value(z) & ((1 << s)-1) == 0) == (z == 0))
    return dict(half_degree=s, scalars=(1 << F.m)-1, polar_ranks=counts)


def exhaustive_fibers():
    # Every function from two bits to two bits is quadratic.
    models = absent = 0
    for table in product(range(4), repeat=4):
        F = QuadraticMap.interpolate(2, 2, table.__getitem__)
        G, _ = high_rank_padding(F, 0, half_degree=2)
        observed = {t: [] for t in range(4)}
        for y in range(1 << G.n):
            out = G.value(y)
            if not out & 3:
                observed[out >> 2].append(y)
        for t, actual in observed.items():
            expected = [x for x in range(4) if table[x] == t]
            check(actual == expected)
            models += len(actual)
            absent += not actual
    return dict(maps=256, prescribed_targets=1024, total_witnesses=models, missing_targets=absent)


def signed_bridge():
    checks = []
    for size in (7, 8):
        clauses = [tuple((1 << j, 1 ^ ((bad >> j) & 1)) for j in range(3))
                   for bad in range(size)]
        F = compile_clauses(3, clauses)
        s = 1 << (F.m-1).bit_length()
        G, target = high_rank_padding(F, 0, half_degree=s)
        hits = [x for x in range(1 << F.n) if G.value(x) == target]
        original = [x for x in range(8)
                    if all(any(((x & mask).bit_count() % 2) == rhs for mask, rhs in c) for c in clauses)]
        check(sorted(x & 7 for x in hits) == original)
        check(all(G.value(x | (1 << F.n)) != target for x in range(8)))
        checks.append(dict(clauses=size, original_models=original, extended_models=hits,
                           padding_bits=2*s, min_polar_rank=2*s-2))
    return checks


def hidden_directions():
    # A translated input chart hides the old three-dimensional input subspace.
    F = QuadraticMap(3, 2, 2, [3, 1, 2], {(0, 1): 1, (1, 2): 3})
    G, _ = high_rank_padding(F, 1, half_degree=4)
    columns = [1 << i for i in range(G.n)]
    for i in range(G.n):
        columns[i] ^= columns[(i+5) % G.n]
    def mixed(x):
        value = G.value(compose(x, columns) ^ 513)
        return value ^ ((value << 1) & ((1 << G.m)-1))
    H = QuadraticMap.interpolate(G.n, G.m, mixed)
    small = []
    for h in range(1 << G.n):
        # Rank directly from derivative evaluations on input basis vectors.
        out_pivots = {}
        for j in range(G.n):
            a = H.value(h ^ (1 << j)) ^ H.value(h) ^ H.value(1 << j) ^ H.constant
            while a:
                i = a.bit_length()-1
                if i not in out_pivots:
                    out_pivots[i] = a
                    break
                a ^= out_pivots[i]
        if len(out_pivots) < 4:
            small.append(h)
    expected = [h for h in range(1 << G.n) if compose(h, columns) < 8]
    check(small == expected and len(small) == 8)
    return dict(directions=1 << G.n, old_subspace_size=len(small), threshold=4)


if __name__ == "__main__":
    print(json.dumps(dict(fields=[field_checks(s) for s in (2, 4)],
                          pencils=[full_pencil(s) for s in (2, 4, 8)],
                          fibers=exhaustive_fibers(), signed=signed_bridge(),
                          hidden=hidden_directions()), indent=2))
