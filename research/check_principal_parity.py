"""Exhaustive and seeded cross-checks, independent low-pivot rank oracle."""
from itertools import product
import json
from random import Random

from affine_section_sat import (certified, compile_sections, from_model,
                                inverse_word, recover_model)
from check_norm_contraction import disguise
from parity_sections import (accepts, affine_pencil, compile_two, paired_target,
                             prescribed_section, solve_occurrences)
from principal_parity import (common_basis, odd_principal, pencil_choice,
                              pencil_hull, principal_span)
from quadratic_witness import QuadraticMap, compose


def rank(words):
    basis = {}
    for w in words:
        while w:
            p = w & -w
            if p not in basis:
                basis[p] = w
                break
            w ^= basis[p]
    return len(basis)


def odd(a, x):
    return (a & x).bit_count() % 2


def check_matrix(matrix, probe=None):
    n = len(matrix)
    actual = [s for s in range(1 << n)
              if rank(row & s for i, row in enumerate(matrix) if s >> i & 1)
              == s.bit_count()]
    span = principal_span(matrix)
    assert len(span) == rank(span) == rank(actual) == rank(span + actual)
    if probe is not None:
        valid = [w for w in actual if odd(probe, w)]
        found = odd_principal(matrix, probe)
        assert found in valid if valid else found is None
    return actual


def principals():
    small = []
    for n in range(5):
        for a in product(range(1 << n), repeat=n):
            check_matrix(a)
        small.append(1 << (n*n))
    rng = Random(5233)
    for n in range(5, 11):
        for k in range(800):
            p = rng.randint(1, 8)
            matrix = [sum(1 << j for j in range(n) if rng.randrange(10) < p and i != j)
                      for i in range(n)]
            check_matrix(matrix, (173*k+1) % (1 << n))
    # There are odd cycles through 0. Cancellations defeat a plain cycle test.
    special = check_matrix([2, 4, 24, 17, 9], 31)
    assert all(not (s.bit_count() % 2) for s in special)
    return dict(all_by_order=small, loopless_seeded=4800, mixed_feasible=special)


def switches():
    rng = Random(421)
    totals = dict(cases=3500, prescribed=0, common_basis=0, simultaneous=0,
                  positive_high_rank=0)
    extra = Random(333)
    for _ in range(totals["cases"]):
        n, k = rng.randrange(7), rng.randrange(9)
        p, b = rng.getrandbits(k), rng.randrange(2)
        a = [rng.getrandbits(n) for i in range(n)]
        pairs = [(rng.getrandbits(n), rng.getrandbits(n)) for i in range(k)]
        left, right = [u for u, v in pairs], [v for u, v in pairs]
        choices, bases = [], []
        for x in range(1 << k):
            cols = [j for j in range(k) if x >> j & 1]
            matrix = list(a)
            for i in range(n):
                for j in cols:
                    if left[j] >> i & 1:
                        matrix[i] ^= right[j]
            if rank(matrix) == n:
                choices.append(x)
            if odd(x, p) == b and all(rank(side[j] for j in cols) == len(cols) == rank(side)
                                      for side in (left, right)):
                bases.append(x)
        hull = pencil_hull(a, pairs)
        if choices:
            start, span = hull
            assert start in choices
            actual = [start ^ x for x in choices]
            assert len(span) == rank(span) == rank(actual) == rank(actual+span)
        else:
            assert hull is None
        good = [x for x in choices if odd(x, p) == b]
        found = pencil_choice(a, pairs, p, b)
        assert found in good if good else found is None
        totals["prescribed"] += bool(good)
        basis = common_basis(left, right, p, b)
        assert basis in bases if bases else basis is None
        totals["common_basis"] += bool(bases)
        rows = [(extra.getrandbits(k), extra.randrange(2)) for _ in range(extra.randrange(6))]
        good = [x for x in choices if all(odd(x, mask) == val for mask, val in rows)]
        ans, h = affine_pencil(a, pairs, rows)
        assert ans in good if good else ans is None
        totals["simultaneous"] += bool(good)
        totals["positive_high_rank"] += bool(good) and h > 0
    return totals


def pinned():
    rng = Random(205)
    count, successes, targets = 0, 0, 0
    for m in range(3, 7):
        for _ in range(32):
            pairs = {(i, m+i): 1 << i for i in range(m)}
            for i in range(m):
                pairs[tuple(sorted(((i+1) % m, (i+2) % m)))] = 1 << i
            a = [rng.getrandbits(m) for _ in range(2*m)]
            f = QuadraticMap(2*m, m, rng.getrandbits(m), a, pairs)
            g, _, change, shift = disguise(f, 0, rng)
            p = rng.getrandbits(m)
            probe = sum(odd(p, v) << i for i, v in enumerate(change))
            for b in (0, 1):
                count += 1
                expected = any(odd(p, x) == b and
                               rank(a[m+j] ^ (x & (1 << j)) for j in range(m)) == m
                               for x in range(1 << m))
                bit = b ^ odd(p, shift)
                inv = prescribed_section(g, probe, bit)
                assert (inv is not None) == expected
                if inv:
                    successes += 1
                    origin, cols = inv
                    for t in range(1 << m):
                        point = origin ^ compose(t, cols)
                        assert g.value(point) == t and odd(probe, point) == bit
                        targets += 1
    f = QuadraticMap(6, 3, 0, [0, 0, 0, 2, 0, 0],
                     {(0, 3): 1, (1, 4): 2, (2, 5): 4, (1, 2): 1})
    assert paired_target(f, 0, 1, 0) == ("OUTSIDE", None)
    assert certified(f, 4, [2, 8, 32])
    # With two-dimensional private spaces compare all directions and offsets.
    two = 0
    for _ in range(45):
        m = 3
        f = QuadraticMap(6, 3, 0, [rng.randrange(8) for _ in range(6)],
                         {(i, m+i): 1 << i for i in range(m)})
        p, b = rng.randrange(64), rng.randrange(2)
        groups = [[v << j for v in (1, 8, 9) if not odd(p, v << j)] for j in range(3)]
        ok = any(rank(f.value(z ^ v) ^ f.value(z) for v in vs) == m
                 for vs in product(*groups) for z in range(64) if odd(p, z) == b)
        result = prescribed_section(f, p, b)
        assert (result is not None) == ok
        if result is not None:
            origin, cols = result
            for t in range(8):
                z = origin ^ compose(t, cols)
                assert f.value(z) == t and odd(p, z) == b
            two += 1
    return dict(disguised=count, successes=successes, images=targets,
                two_dimensional=45, two_dimensional_success=two, missed_general_section=True)

def satisfies(formula, model):
    return all(any(model[abs(t)] == (t > 0) for t in c) for c in formula)


def signed():
    rng = Random(6023)
    data = [[], [()], [(1,), (-1,)], [(1, 1), (-1, 2)], [(9999999, -9999999)],
            [(1, 2), (-1, 2), (1, -2), (-1, -2)]]
    for _ in range(180):
        data.append([tuple(rng.choice((-1, 1))*rng.randrange(1, 5)
                           for _ in range(rng.randint(1, 3))) for _ in range(rng.randint(1, 4))])
    flags = leaders = pinned_words = wins = 0
    for formula in data:
        groups, first, second = compile_two(formula)
        names = sorted(groups)
        models = []
        for bits in product([False, True], repeat=len(groups)):
            d = dict(zip(names, bits))
            if satisfies(formula, d):
                models.append(d)
        status, model = solve_occurrences(formula)
        assert status == ("SAT" if models else "UNSAT")
        assert model in models if models else model is None
        flat = [t for c in formula for t in c]
        for word in range(1 << len(flat)):
            flags += 1
            equal = all(len({word >> i & 1 for i in group}) == 1 for group in groups.values())
            ok = [(word >> i & 1) == (t > 0) for i, t in enumerate(flat)]
            valid = True
            k = 0
            for c in formula:
                valid &= any(ok[k:k+len(c)])
                k += len(c)
            assert accepts(first, word) == equal and accepts(second, word) == valid
        if not formula or not all(formula):
            continue
        compiled = compile_sections(formula)
        f, layers, edges = compiled
        any_affine = False
        for selected in product(*layers):
            leaders += 1
            origin = inverse_word(compiled, 0, selected)
            cols = [origin ^ inverse_word(compiled, 1 << j, selected) for j in range(f.m)]
            affine = certified(f, origin, cols)
            assert affine == all(i not in selected or j not in selected for i, j in edges)
            any_affine |= affine
            if affine:
                assert recover_model(compiled, formula, origin, cols) in models
            values = (range(1 << f.m) if f.m <= 6 else [rng.getrandbits(f.m) for _ in range(3)])
            for t in values:
                x = inverse_word(compiled, t, selected)
                assert not (x & 1) and f.value(x) == t
                pinned_words += 1
        assert any_affine == bool(models)
        if models:
            wins += 1
            assert recover_model(compiled, formula, *from_model(compiled, formula, models[0])) in models
    # Enumerate *every* affine inverse candidate on the contradictory units.
    f, _, _ = compile_sections([(1,), (-1,)])
    pre = [[x for x in range(0, 1 << f.n, 2) if f.value(x) == t] for t in [0, 1, 2, 4, 8]]
    attempts = 0
    for o, *xs in product(*pre):
        attempts += 1
        assert not certified(f, o, [x ^ o for x in xs])
    obstruction = []
    for copies in range(1, 5):
        clauses = [tuple(t*(i+3*k) for i, t in enumerate(s, 1))
                   for k in range(copies) for s in product([-1, 1], repeat=3)]
        groups, _, (matrix, updates) = compile_two(clauses)
        ties = [((1 << g[0]) | (1 << i), 0) for g in groups.values() for i in g[1:]]
        result, h = affine_pencil(matrix, updates, ties)
        assert result is None and h == 3*copies
        obstruction.append(dict(variables=3*copies, high=h, patterns=1 << h))
    return dict(formulas=len(data), switch_words=flags, leader_selections=leaders,
                pinned_targets=pinned_words, from_model=wins, rejected_affine_candidates=attempts,
                exponential_control=obstruction)


if __name__ == "__main__":
    print(json.dumps(dict(principals=principals(), pencils=switches(), sections=pinned(),
                          signed=signed()), sort_keys=True, indent=2))
