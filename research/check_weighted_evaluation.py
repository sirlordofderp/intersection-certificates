"""Independent cube, graph, and prescribed-probe checks for weighted evaluation."""
from collections import Counter
from itertools import combinations, product
import json
from random import Random

from affine_shortfall import BinaryField, combine
from check_affine_shortfall import brute_moment
from residual_moment import evaluate, recover


def check(ok):
    if not ok:
        raise AssertionError("weighted evaluation disagrees with independent check")


def numeric_tests():
    field = BinaryField(4)
    count = 0
    for n, h in [(0, 3), (1, 3), (2, 2)]:
        forms = list(product(range(4), repeat=n+1))
        for rows in product(forms, repeat=h):
            check(evaluate(n, rows, field)[0] == brute_moment(rows, n, field))
            count += 1
    rng = Random(97131)
    for _ in range(550):
        n = rng.randrange(7)
        rows = []
        for _ in range(rng.randrange(12)):
            scalar = rng.randrange(1, 4)
            values = [0, scalar] if rng.randrange(3) == 0 else range(4)
            rows.append([rng.choice(values) for _ in range(n+1)])
        check(evaluate(n, rows, field)[0] == brute_moment(rows, n, field))
    return dict(exhaustive=count, larger_seeded=550)


def raw_sum(n, clauses, weights, field):
    models, total = set(), 0
    for x in range(1 << n):
        value, valid = 1, True
        for clause, group in zip(clauses, weights):
            members = [w for (mask, rhs), w in zip(clause, group)
                       if (x & mask).bit_count() % 2 == rhs]
            valid &= bool(members)
            factor = 0
            for w in members:
                factor ^= w
            value = field.mul(value, factor)
        if valid:
            models.add(x)
        total ^= value
    return total, models


def recovery_tests():
    rng, outcomes = Random(455191), Counter()
    for field in (BinaryField(4), BinaryField(8)):
        for _ in range(360):
            n = rng.randrange(7)
            clauses = [[(rng.randrange(1 << n), rng.randrange(2))
                        for _ in range(rng.randrange(1, 5))]
                       for _ in range(rng.randrange(10))]
            weights = [[rng.randrange(field.size) for _ in c] for c in clauses]
            total, models = raw_sum(n, clauses, weights, field)
            rows = [combine(c, w, n) for c, w in zip(clauses, weights)]
            check(evaluate(n, rows, field)[0] == total)
            status, witness = recover(n, clauses, weights, field)
            if total:
                check(status == "SAT" and witness in models)
                outcomes["recovered"] += 1
            else:
                check((status, witness) == ("NO_HIT", None))
                outcomes["satisfiable_miss" if models else "unsatisfiable"] += 1
    return dict(outcomes)


def graph_tests():
    cases = 0
    for field in (BinaryField(4), BinaryField(8)):
        for n in range(5):
            edges = list(combinations(range(n), 2))
            for selection in range(1 << len(edges)):
                chosen = [pair for i, pair in enumerate(edges) if selection >> i & 1]
                masks = [(1 << u) | (1 << v) for u, v in chosen]
                odd = sum(all((x & mask) != mask for mask in masks)
                          for x in range(1 << n)) % 2
                for a in range(2, field.size):
                    rows, expected = [], odd
                    for u, v in chosen:
                        clause = [(1 << u, 0), (1 << v, 0)]
                        for pair in [(1, a), (a, a ^ 1), (a ^ 1, 1)]:
                            rows.append(combine(clause, pair, n))
                        expected = field.mul(expected, field.mul(a, a ^ 1))
                    check(evaluate(n, rows, field)[0] == expected)
                    cases += 1
    return cases


def scalable_hits():
    results, field = [], BinaryField(4)
    for b in (4, 12, 24):
        pins = [[(1 << j, 0)] for j in range(b)]
        pairs = [[((1 << i) | (1 << j), 0)] for i, j in combinations(range(b), 2)]
        mixed = [[(1 << (b+i), 1), (1 << i, 0)] for i in range(b)]
        clauses = pins + pairs + mixed
        weights = [[1] for _ in pins+pairs] + [[1, 2] for _ in mixed]
        rows = [combine(c, w, 2*b) for c, w in zip(clauses, weights)]
        check(evaluate(2*b, rows, field) == (1, (b, b)))
        check(recover(2*b, clauses, weights, field) == ("SAT", ((1 << b)-1) << b))
        results.append(dict(variables=2*b, clauses=len(clauses),
                            original_deficiency=len(pairs), free_dimension=b,
                            residual_rows=b, moment=1))
    return results


def ordinary_bipartite_hits():
    """Distinct ordinary binary clauses; all weights are fixed deterministically."""
    field, results = BinaryField(4), []
    for b in (2, 6, 17):
        edges = [[(1 << i, 1), (1 << (b+j), 1)] for i in range(b) for j in range(b)]
        extras = [[(1 << (2*b+i), 1), (1, 1)] for i in range(b)]
        clauses = edges + extras + [[(1, 1), (1 << b, 0)]]
        weights = [[1, 1] for _ in edges] + [[1, 2] for _ in range(b+1)]
        rows = [combine(c, w, 3*b) for c, w in zip(clauses, weights)]
        check(evaluate(3*b, rows, field) == (3, (b+1, b+1)))
        status, x = recover(3*b, clauses, weights, field)
        check(status == "SAT" and all(any((x & mask != 0) == bool(rhs)
                                          for mask, rhs in c) for c in clauses))
        results.append(dict(variables=3*b, clauses=len(clauses), original_deficiency=(b-1)**2,
                            residual_surplus=0, moment=3))
    return results


def ternary_probe_tests():
    """Check each prescribed status and uniqueness by searching the full Boolean cube."""
    checked = 0
    for m in range(6):
        for pattern in product("ABC", repeat=m):
            active = [0, 1] + [j for j, s in enumerate(pattern, 2) if s == "A"]
            n = m+2
            rows = [0]*n
            for i, j in zip(active, active[1:]+active[:1]):
                rows[i] = (1 << i) | (1 << j)
            for j, s in enumerate(pattern, 2):
                if s != "A":
                    rows[1] |= 1 << j
                    rows[j] = 1 if s == "B" else (1 << j) | 3
            expected = sum(1 << i for i in active)
            solutions = []
            for x in range(1, 1 << n, 2):
                y = sum(((x & r).bit_count() % 2) << j for j, r in enumerate(rows))
                if not (x & y):
                    solutions.append((x, y))
            check(solutions == [(expected, sum(1 << j for j, s in enumerate(pattern, 2)
                                                if s == "B"))])
            checked += 1
    return checked


if __name__ == "__main__":
    print(json.dumps(dict(numeric=numeric_tests(), original_clauses=recovery_tests(),
                          graph_weights=graph_tests(), growing_deficiency=scalable_hits(),
                          ordinary_binary_clauses=ordinary_bipartite_hits(),
                          ternary_prescribed_probe_instances=ternary_probe_tests()), indent=2))
