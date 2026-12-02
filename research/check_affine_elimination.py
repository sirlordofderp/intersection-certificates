"""Independent finite-set, change-of-basis, and original-formula checks."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from random import Random

from affine_elimination import flat, hidden_nest_order, normals, project_bad, solve


def check(condition):
    if not condition:
        raise AssertionError("affine elimination disagrees with an independent check")


def span(vectors):
    result = {0}
    for v in vectors:
        result |= {x ^ v for x in result}
    return frozenset(result)


def holds(clause, x):
    return any((x & v).bit_count() % 2 == b for v, b in clause)


def exhaustive_fibers():
    flats = sorted({f for k in range(3)
                    for eqs in combinations(product(range(1, 4), range(2)), k)
                    if (f := flat(eqs)) is not None})
    count = Counter()
    for bits in range(1 << len(flats)):
        chosen = [f for i, f in enumerate(flats) if bits >> i & 1]
        clauses = [[(v, 1-b) for v, b in f] for f in chosen]
        good = {x for x in range(4) if all(holds(c, x) for c in clauses)}
        for d in (1, 2, 3):
            image = project_bad(chosen, d)
            survivors = {x for x in range(4)
                         if all(any((x & v).bit_count() % 2 != b for v, b in f) for f in image)}
            check(survivors == good | {x ^ d for x in good})
        status, x, _ = solve(2, clauses)
        check((status == "SAT" and x in good) if good else (status, x) == ("UNSAT", None))
        count[status] += 1
    return dict(count)


def all_scope_families():
    # Truth-table oracle enumerates all ordered bases, not hyperplane tests.
    universe = list(range(1, 8))
    spaces = sorted({span(c) for k in (1, 2) for c in combinations(universe, k)},
                    key=lambda s: (len(s), sorted(s)))
    index = {s: i for i, s in enumerate(spaces)}
    positive = set()
    for basis in permutations(universe, 3):
        if len(span(basis)) < 8:
            continue
        masks = [sum(1 << j for j in c) for k in (1, 2) for c in combinations(range(3), k)]
        ids = [index[span(basis[j] for j in range(3) if mask >> j & 1)] for mask in masks]
        for bits in range(64):
            chosen = [s for i, s in enumerate(masks) if bits >> i & 1]
            for j in range(3):
                touching = sorted((s for s in chosen if s >> j & 1), key=int.bit_count)
                if any(a & b != a for a, b in zip(touching, touching[1:])):
                    break
                chosen = [s & ~(1 << j) for s in chosen]
            else:
                positive.add(sum(1 << i for j, i in enumerate(ids) if bits >> j & 1))
    bases = [normals(flat((v, 0) for v in sorted(s))) for s in spaces]
    for bits in range(1 << len(spaces)):
        h = hidden_nest_order([b for i, b in enumerate(bases) if bits >> i & 1])
        check((h is not None) == (bits in positive))
    return dict(families=1 << len(spaces), recognized=len(positive))


def pyramid(d):
    clauses = []
    for i in range(d):
        x, y = 2+2*i, 3+2*i
        clauses += [[-1, x, y], [-1, -x, -y], [1, -x], [1, -y]]
    for j in range(2*d+2, 3*d+3):
        clauses += [[1, j], [-1, -j]]
    return 3*d+2, clauses


def pyramids():
    results = []
    for d in (2, 5, 12, 24):
        n, signed = pyramid(d)
        clauses = [[(1 << (abs(lit)-1), int(lit > 0)) for lit in c] for c in signed]
        status, x, stats = solve(n, clauses, signed_fallback=False)
        check(status == "SAT" and all(any(bool(x >> (abs(lit)-1) & 1) == (lit > 0)
                                          for lit in c) for c in signed))
        # An invertible dense parity mixing of all literal coordinates.
        rng = Random(993+d)
        basis = [1 << j for j in range(n)]
        for _ in range(5*n):
            i, j = rng.sample(range(n), 2)
            basis[i] ^= basis[j]
        coded = [[(basis[abs(lit)-1], int(lit > 0)) for lit in c] for c in signed]
        status, y, hidden = solve(n, coded, signed_fallback=False)
        check(status == "SAT" and all(holds(c, y) for c in coded))
        results.append(dict(d=d, variables=n, clauses=len(signed), deficiency_at_least=3*d,
                            model_count=(1 << d)+1, peak=stats["peak"], mixed_peak=hidden["peak"]))
    return results


def other_tests():
    rng, counts = Random(57328), Counter()
    for _ in range(360):
        n = rng.randrange(1, 7)
        cs = [[(rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(1, 5))]
              for _ in range(rng.randrange(2, 14))]
        good = {x for x in range(1 << n) if all(holds(c, x) for c in cs)}
        status, x, _ = solve(n, cs)
        check(status == "OUTSIDE" or ((status == "SAT" and x in good) if good else
                                       (status, x) == ("UNSAT", None)))
        counts[status] += 1
    rows = (5, 26, 27, 22, 15)
    coupled = [[(1 << i, 0), (r, 0)] for i, r in enumerate(rows)] + [[(3, 1)]]
    status, x, stats = solve(5, coupled)
    check(status == "SAT" and x in (14, 21, 22))
    return dict(seeded=counts, old_cancellation_witness=x, old_fixture_steps=stats)


if __name__ == "__main__":
    print(json.dumps(dict(fibers=exhaustive_fibers(), recognition=all_scope_families(),
                          pyramids=pyramids(), other=other_tests()), indent=2))
