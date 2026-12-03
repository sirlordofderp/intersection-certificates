"""Truth-table and direct matrix oracles for hidden norm contraction and its boundary."""
import json
from itertools import combinations
from random import Random

from high_rank_padding import coupled_padding, high_rank_padding, tower_mul
from norm_contraction import _center, _coordinates, _operator_space, contract, forced_slice
from quadratic_witness import QuadraticMap, _solve_before_norm_contraction, compile_clauses, compose, solve


def check(condition):
    if not condition:
        raise AssertionError("norm contraction regression")


def disguise(F, target, rng, translate_output=True):
    def basis(n):
        columns = [1 << i for i in range(n)]
        for _ in range(4*n if n > 1 else 0):
            i, j = rng.sample(range(n), 2)
            columns[i] ^= columns[j]
        return columns
    c, o, shift = basis(F.n), basis(F.m), rng.getrandbits(F.n)
    out = rng.getrandbits(F.m) if translate_output else 0
    def raw(z):
        return compose(F.value(compose(z, c) ^ shift), o) ^ out
    return QuadraticMap.interpolate(F.n, F.m, raw), compose(target, o) ^ out, c, shift


def small_norms():
    totals = dict(singleton=0, multiple=0, empty=0)
    for a in range(4):
        for b in range(4):
            def norm(z):
                u, v = z & 3, z >> 2
                return (tower_mul(2, a, tower_mul(2, u, u)) ^ tower_mul(2, u, v)
                        ^ tower_mul(2, b, tower_mul(2, v, v)))
            for center in range(16):
                F = QuadraticMap.interpolate(4, 2, lambda z: norm(z ^ center))
                for target in range(4):
                    points = [z for z in range(16) if norm(z ^ center) == target]
                    step = forced_slice(F, target)
                    if len(points) == 1:
                        check(step == (points[0], []))
                        totals["singleton"] += 1
                    else:
                        check(step is None)
                        totals["multiple" if points else "empty"] += 1
    return totals


def arbitrary_soundness():
    rng = Random(7831)
    hits = 0
    for i in range(240):
        n, m = (4, 2) if i < 120 else (6, 3)
        F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                         {p:rng.getrandbits(m) for p in combinations(range(n), 2)})
        t = rng.getrandbits(m)
        step = forced_slice(F, t)
        if step is not None:
            a, h = step
            points = {x for x in range(1 << n) if F.value(x) == t}
            recovered = {a ^ compose(v, h) for v in range(1 << len(h))}
            check(points <= recovered and len(h) < n)
            hits += 1
    return dict(trials=240, recognized=hits)


def false_centers():
    # These corruptions preserve both axis restrictions and the (1,1) cross
    # sample while planting a second zero away from them.
    s = 4
    clean, _ = high_rank_padding(QuadraticMap(0,0,0,[],{}),0,half_degree=s)
    failures = 0
    for i in range(1,s):
        for j in range(1,s):
            extra = (1 << i) | (1 << (s+j))
            pairs = clean.pairs.copy()
            edge = i, s+j
            pairs[edge] = pairs.get(edge,0) ^ clean.value(extra)
            damaged = QuadraticMap(2*s,s,clean.constant,clean.linear,pairs)
            check(damaged.value(0) == damaged.value(extra) == 0)
            check(all(damaged.value(x) == clean.value(x) for x in
                      [*range(1 << s), *(v << s for v in range(1 << s)), 1 | (1 << s)]))
            check(_center(damaged,0) is None)
            failures += 1
    return dict(rejected_corruptions=failures)


def output_masks():
    rng = Random(9931)
    checked = 0
    for s in (4, 8):
        for m in range(1, s+1):
            for active in sorted({0, 1, m//2, m}):
                n = 3
                original = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(active) for _ in range(n)],
                            {p:rng.getrandbits(active) for p in combinations(range(n), 2)})
                t = rng.getrandbits(m)
                G, goal = high_rank_padding(original, t, half_degree=s)
                F, y, c, shift = disguise(G, goal, rng)
                step = forced_slice(F, y)
                check(step is not None)
                a, h = step
                check(len(h) == n and (compose(a,c) ^ shift) >> n == 0)
                lifted = [(a ^ compose(w,h)) for w in range(1 << n)]
                source = {i for i in range(8) if original.value(i) == t}
                actual = {compose(x,c) ^ shift for x in lifted if F.value(x) == y}
                check({compose(x,c) ^ shift for x in lifted} == set(range(8)) and actual == source)
                checked += 1
    return dict(disguised_systems=checked, padding_degrees=[4,8], includes_all_outputs_masked=True)


def repeated():
    rng = Random(584)
    original = QuadraticMap(2, 1, 1, [1, 0], {(0,1):1})
    G, t = high_rank_padding(original, 0, half_degree=4)
    G, t, _, _ = disguise(G,t,rng)
    F, y = high_rank_padding(G,t,half_degree=8)
    F, y, _, _ = disguise(F,y,rng)
    residual, a, h, removed = contract(F,y)
    check(removed == [16,8] and residual.n == 2)
    restricted = [w for w in range(4) if residual.value(w) == y]
    check(len(restricted) == 1 and all(F.value(a ^ compose(w,h)) == y for w in restricted))
    return dict(variables=F.n, removed=removed, residual_variables=residual.n, models=len(restricted))


def other_field_degrees():
    # Independent polynomial-basis construction. Six has two maximal proper subfields.
    reports = []
    for s, modulus in ((3, 0b1011), (6, 0b1000011)):
        field = range(1 << s)
        def mul(a, b):
            acc = 0
            for _ in range(s):
                if b & 1:
                    acc ^= a
                a <<= 1
                if a >> s:
                    a ^= modulus
                b >>= 1
            return acc
        check(all(len({mul(a,b) for b in field}) == len(field) for a in field[1:]))
        split = {mul(z,z)^z for z in field}
        e = next(z for z in field if z not in split)
        rng = Random(792+s)
        for active in (0, 1, s):
            f = QuadraticMap(3, s, 0, [rng.getrandbits(active) for _ in range(3)],
                             {p:rng.getrandbits(active) for p in combinations(range(3),2)})
            def raw(point):
                x = point & 7
                u = (point >> 3) & (len(field)-1)
                v = point >> (3+s)
                norm = mul(u,u) ^ mul(u,v) ^ mul(e,mul(v,v))
                return norm | ((f.value(x) ^ mul(mul(u,u),v)) << s)
            G = QuadraticMap.interpolate(3+2*s, 2*s, raw)
            goal = f.value(2) << s
            H, y, c, shift = disguise(G,goal,rng)
            a, h = forced_slice(H,y)
            check(len(h) == 3 and {compose(a ^ compose(x,h),c)^shift for x in range(8)} == set(range(8)))
        reports.append(dict(field_degree=s, mask_cases=3))
    return reports


def signed_targets():
    reports = []
    for count in (3,4):
        clauses = [[(1 << i, 1 ^ (bad >> i & 1)) for i in range(2)] for bad in range(count)]
        F = compile_clauses(2,clauses)
        G,t = high_rank_padding(F,0,half_degree=4)
        H,y,c,shift = disguise(G,t,Random(411+count))
        residual,a,h,steps = contract(H,y)
        expected = {x for x in range(4) if all(any(((x & v).bit_count() % 2) == b
                                                    for v,b in clause) for clause in clauses)}
        actual = {compose(a ^ compose(z,h),c)^shift for z in range(1 << residual.n)
                  if residual.value(z) == y}
        check(steps == [8] and actual == expected)
        status, witness, _ = solve(H,y)
        check(status == ("SAT" if expected else "UNSAT"))
        if witness is not None:
            check(compose(witness,c)^shift in expected and H.value(witness) == y)
        reports.append(dict(clauses=count, original_models=sorted(expected), solver=status))
    return reports


def legacy_cases():
    out = []
    for positive in (True, False):
        rng = Random(0)
        n = m = 4
        F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                         {p:rng.getrandbits(m) for p in combinations(range(n),2)})
        values = [F.value(x) for x in range(1 << n)]
        t = F.value(rng.getrandbits(n)) if positive else next(i for i in range(16) if i not in values)
        G, goal = high_rank_padding(F,t,half_degree=16)
        H, y, c, shift = disguise(G,goal,rng)
        before = _solve_before_norm_contraction(H,y)[0]
        result, x, stats = solve(H,y)
        check(before == "OUTSIDE" and result == ("SAT" if positive else "UNSAT"))
        if positive:
            original = compose(x,c) ^ shift
            check(original < 16 and F.value(original) == t and H.value(x) == y)
        else:
            check(x is None and t not in values)
        out.append(dict(variables=H.n, outputs=H.m, target=y, original_target=t, previous=before,
                        result=result, witness=x, original_witness=original if positive else None,
                        removed=stats["norm_contraction"]["removed"]))
    return out


def rank(words):
    pivots = {}
    for w in words:
        while w:
            k = w.bit_length()-1
            if k not in pivots:
                pivots[k] = w
                break
            w ^= pivots[k]
    return len(pivots)


def coupled():
    F = QuadraticMap(1,1,0,[1],{})
    G,t = coupled_padding(F,1,half_degree=4)
    n = G.n
    B = [[G.value((1 << i) ^ (1 << j)) ^ G.value(1 << i) ^ G.value(1 << j) ^ G.constant
          for j in range(n)] for i in range(n)]
    # Build the transpose of the adjoint constraint matrix one elementary
    # endomorphism at a time. Each entry is obtained from function evaluations.
    def violation(i,j):
        return sum(((B[i][v] if u==j else 0) ^ (B[u][i] if v==j else 0)) << (G.m*k)
                   for k,(u,v) in enumerate(combinations(range(n),2)))
    dimension = n*n-rank(violation(i,j) for i in range(n) for j in range(n))
    check(dimension == 1 and [x for x in range(1 << n) if G.value(x)==t] == [1])
    ranks = [rank(sum(((b & char).bit_count()%2) << j for j,b in enumerate(row)) for row in B)
             for char in range(1,1 << G.m)]
    check(min(ranks) >= 6)
    F = QuadraticMap(3,2,3,[1,2,3],{(0,1):1,(1,2):2})
    G,t = coupled_padding(F,F.value(5),half_degree=16)
    H,y,c,shift = disguise(G,t,Random(932),translate_output=False)
    witness = _coordinates(c)(5 ^ shift)
    check(H.value(witness) == y and compose(witness,c) ^ shift == 5)
    check(len(_operator_space(H)) == 1 and forced_slice(H,y) is None)
    from quadratic_witness import _solve_before_pfaffian
    status, x, _ = _solve_before_pfaffian(H,y)
    check(status == "OUTSIDE" and x is None)
    return dict(small_adjoints=dimension, small_minimum_rank=min(ranks), small_scalars=len(ranks),
                variables=H.n, outputs=H.m, target=y, witness=witness, original_witness=5,
                guaranteed_minimum_rank=30, solver=status)


if __name__ == "__main__":
    print(json.dumps(dict(norm_fibers=small_norms(), arbitrary=arbitrary_soundness(), false_centers=false_centers(),
                          masks=output_masks(), other_degrees=other_field_degrees(), repeated=repeated(),
                          signed=signed_targets(),
                          former_misses=legacy_cases(), new_boundary=coupled()), indent=2))
