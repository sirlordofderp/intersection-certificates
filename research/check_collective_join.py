"""Independent truth tables and adversarial families for the collective projection study."""
from itertools import combinations, product
import json
from random import Random

from check_norm_contraction import disguise
from coded_products import encode, factors, holds, product_map
from fibre_projection import directions, project, remainder, row_space, solve_factors, spectrum
from parity_sat import parity
from quadratic_core import contract, recognize, restore, solve_core, solve_spectral
from quadratic_witness import QuadraticMap, compile_clauses, compose
from walsh_join import join, lift_rows, project_rows, solve_signed


def truth(row, x):
    return sum(c * (-1)**((x & s).bit_count()) for s, c in row.items()) % 3 != 0


def random_joins():
    rng = Random(43109)
    contexts = partial = 0
    for _ in range(400):
        n = rng.randrange(7)
        size = 1 << n
        def row():
            return {s: rng.randint(1, 2) for s in rng.sample(range(size), rng.randrange(size+1))}
        fs = [[row() for _ in range(rng.randint(1, 3))] for _ in range(rng.randint(1, 5))]
        def test(rows, x):
            return any(truth(f, x) for f in rows)
        models = {x for x in range(size) if all(test(rows, x) for rows in fs)}
        for budget in (2, size):
            status, word = join(fs, budget)
            if status == "OUTSIDE":
                assert budget < size
            elif status == "SAT":
                assert word in models
            else:
                assert status == "UNSAT" and not models
        exterior = row_space(rng.randrange(size) for _ in range(rng.randrange(n+1)))
        obs = lambda w: tuple(parity(w & s) for s in exterior.values())
        possible = {obs(x) for x in range(size) if test(fs[0], x)}
        projected = project_rows(fs[0], exterior, size)
        partial += 0 < len(possible) < 1 << len(exterior)
        for x in range(size):
            contexts += 1
            assert test(projected, x) == (obs(x) in possible)
            if test(projected, x):
                y = lift_rows(fs[0], exterior, x)
                assert test(fs[0], y) and obs(x) == obs(y)
    assert join([], 1) == ("SAT", 0) and join([[]], 1) == ("UNSAT", None)
    return dict(systems=400, contexts=contexts, proper=partial)


def cyclic():
    assert solve_signed([()]) == ("UNSAT", None)
    assert solve_signed([(-10**60,), (10**60, -10**60)]) == ("SAT", {10**60: False})
    for n in (6, 24, 100):
        # Invertible triangular parity mixing. Neither projection uses a supplied decomposition.
        forms = [(1 << (i+1))-1 for i in range(n)]
        fs = [[{forms[(i+j) % n]: 1 for j in range(3)}] for i in range(n)]
        status, word = join(fs, 16)
        assert status == "SAT" and all(truth(f, word) for f, in fs)
        assert join(fs + [[{0: 1, m: 1}] for m in forms[:3]], 64)[0] == "UNSAT"
        formula = [tuple(sign*(1+(i+j) % n) for j in range(3))
                   for i in range(n) for sign in (-1, 1)]
        status, model = solve_signed(formula)
        assert status == "SAT" and all(any(model[abs(t)] == (t > 0) for t in c) for c in formula)
        assert solve_signed(formula + [(1,), (2,), (3,)])[0] == "UNSAT"
    return dict(lengths=[6, 24, 100], mixed_budget=16, signed_both_outcomes=True)


def vector_gap():
    for r in (2, 5, 32):
        A, B = {}, {}
        for i in range(r):
            for j in range(4):
                bit = 1 << (r+4*i+j)
                f = A if j < 2 else B
                f[bit] = 1
                f[bit ^ (1 << i)] = 2
        a, b = A | B, A | {m: 3-c for m, c in B.items()}
        assert project(a, row_space(directions(b)), 2**r) is None
        budget = 8*r + (r+1)**2
        pins = list(range(1 << r)) if r <= 5 else [0, 1, 1 << (r-1), (1 << r)-1]
        for w in pins:
            fs = [a, b] + [{0: 1, 1 << i: 1+(w >> i & 1)} for i in range(r)]
            status, word = join([[f] for f in fs], budget)
            assert status == ("SAT" if w else "UNSAT")
            if w:
                assert word % (1 << r) == w and all(truth(f, word) for f in fs)
            if r == 2:
                assert bool(w) == any(all(truth(f, x) for f in fs) for x in range(1 << (5*r)))
    return dict(shared=32, dictionary_budget=budget, scalar_terms_at_least=65536)


def levels():
    # Every nonzero ternary function confined to either level of a small inner product.
    report = []
    for t in (1, 2):
        size = 1 << (2*t)
        for level in (0, 1):
            where = [x for x in range(size) if parity(x & (x >> t) & ((1 << t)-1)) == level]
            minimum = size
            for values in product(range(3), repeat=len(where)):
                if not any(values):
                    continue
                data = [0]*size
                for j, v in zip(where, values):
                    data[j] = v
                minimum = min(minimum, len(spectrum(data, [1 << j for j in range(2*t)])))
            assert minimum >= 1 << t
            report.append(dict(pairs=t, level=level, checked=3**len(where)-1, minimum=minimum))
    return report


def cores():
    rng = Random(333993)
    outcomes = dict(SAT=0, UNSAT=0, OUTSIDE=0)
    for _ in range(600):
        n, m = rng.randrange(8), rng.randrange(7)
        F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                         {ij: rng.getrandbits(m) for ij in combinations(range(n), 2) if rng.randrange(2)})
        target = rng.getrandbits(m)
        models = {x for x in range(1 << n) if F.value(x) == target}
        core, history, free = contract(F, target)
        if core is None:
            assert not models
        else:
            reduced = {x for x in range(1 << core.n) if core.value(x) == 0}
            lifted = {restore(x, history) for x in reduced}
            assert lifted <= models and len(lifted) == len(reduced)
            assert len(models) == len(reduced) << free
        status, word, stats = solve_core(F, target)
        outcomes[status] += 1
        if status != "OUTSIDE":
            assert stats["count"] == len(models)
            assert (word in models) if models else (word is None and status == "UNSAT")
    # A stable, large, positive core. This is an exit for this rule alone.
    n = 24
    F = QuadraticMap(n, n, 0, [0]*n, {tuple(sorted((i, (i+1) % n))): 1 << i for i in range(n)})
    state, _, info = solve_core(F, (1 << n)-1)
    assert state == "OUTSIDE" and info["steps"] == 0 and F.value((1 << n)-1) == (1 << n)-1
    return dict(random=outcomes, stable_cycle=n)


def recognition():
    # All ternary functions on three bits, classified independently by third difference.
    good = 0
    for values in product(range(3), repeat=8):
        row = spectrum(values, [1, 2, 4])
        F = recognize([row], 3)
        assert (F is None) == bool(values.count(0) % 2)
        if F is not None:
            good += 1
            assert all(F.value(x) == (values[x] == 0) for x in range(8))
    return dict(total=3**8, quadratic=good)


def interfaces():
    rng = Random(23020)
    counts = {}
    for s in (2, 3):
        F = QuadraticMap(2, 1, 0, [0, 0], {(0, 1): 1})
        n, rows = encode(F, 1, s)
        M = len(rows)
        low = (n-F.n-M+1)//2
        fs = factors(rows)
        for f, (z, u, _, v, _) in zip(fs, rows):
            obs = row_space(directions(f))
            assert len(obs) == 3 and all(not remainder(m, obs) for m in (z, u, v))
        sets = (list(combinations(range(M), 2)) + list(combinations(range(M), 3)) if s == 2
                else [rng.sample(range(M), t) for t in range(4, 8) for _ in range(60)])
        for group in sets:
            exterior = row_space(m for i, f in enumerate(fs) if i not in group for m in directions(f))
            chosen = [rows[i] for i in group]
            assert all(not remainder(m, exterior) for _, u, _, v, _ in chosen for m in (u, v))
            assert len(row_space(u >> F.n & ((1 << low)-1) for _, u, _, _, _ in chosen)) == len(group)
            assert len(row_space(v >> (F.n+low) & ((1 << low)-1) for _, _, _, v, _ in chosen)) == len(group)
            assert len(row_space(remainder(z, exterior) for z, *_ in chosen)) == len(group)-1
        counts[str(M)] = len(sets)
        assert join([[f] for f in fs], 10) == ("OUTSIDE", None)
        status, word, stats = solve_spectral(fs, n)
        assert status == "SAT" and stats["count"] == 1 << (2*low)
        assert holds(rows, word) and word & 3 == 3
        assert stats["inputs"] == 2 and stats["outputs"] == 1
        if s == 2:
            status, word = solve_factors(fs, 10)
            assert status == "SAT" and holds(rows, word)
    return dict(interface_checks=counts, largest_inputs=n, recovered_count=stats["count"])


def hidden():
    rng = Random(122422)
    cases = 0
    for s in (1, 2):
        for target in (0, 1, 2, 3):
            source = QuadraticMap(2, 2, 0, [0, 0], {(0, 1): 3})
            n, rows = encode(source, target, s)
            F = product_map(n, rows)
            original = {x for x in range(4) if source.value(x) == target}
            if s == 1:
                exact = {x for x in range(1 << n) if holds(rows, x)}
                assert exact == {x for x in range(1 << n) if F.value(x) == 0}
                assert {x & 3 for x in exact} == original
            H, t, columns, offset = disguise(F, 0, rng)
            status, word, stats = solve_core(H, t)
            assert status == ("SAT" if original else "UNSAT")
            assert stats["count"] == len(original) << (4 if s == 1 else 20)
            if original:
                x = compose(word, columns) ^ offset
                assert holds(rows, x) and x & 3 in original
            cases += 1
    for cnf in [[(1,-2,3),(-3,2)], [(1,),(-1,)], [()], [], [(1,), (2,), (-1,-2)]]:
        source = compile_clauses(3, [[(1 << (abs(j)-1), int(j>0)) for j in clause] for clause in cnf])
        valid = {x for x in range(8) if all(any((x >> (abs(j)-1) & 1) == (j>0) for j in c) for c in cnf)}
        n, rows = encode(source, 0, 2)
        status, word, stats = solve_spectral(factors(rows), n)
        assert status == ("SAT" if valid else "UNSAT") and stats["count"] == len(valid) << (10*source.m)
        if word is not None:
            assert holds(rows, word) and word & 7 in valid
    return dict(affine_disguises=cases, signed_roundtrips=5)


if __name__ == "__main__":
    print(json.dumps(dict(joins=random_joins(), cycles=cyclic(), gap=vector_gap(), levels=levels(),
                          cores=cores(), recognition=recognition(), codes=interfaces(), hidden=hidden()), indent=2))
