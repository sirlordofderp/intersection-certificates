"""Truth tables and growing cases for coordinated quadratic search."""
from collections import Counter
from itertools import combinations, product
import json
from random import Random

from affine_shortfall import BinaryField
from affine_elimination import solve as solve_flats
from quadratic_witness import (QuadraticMap, _solve_before_guarded_projection, affine_fiber_bound, algebraic_search, compile_clauses,
                               flat_presentation, kernel, quadratic_decoder,
                               compose, section, small_masks, solve, solve_clauses)


def check(ok):
    if not ok:
        raise AssertionError("quadratic witness check failed")


def check_map(F):
    values = [F.value(x) for x in range(1 << F.n)]
    decoder = quadratic_decoder(F)
    if decoder is not None:
        check(all(values[decoder.value(y)] == y for y in range(1 << F.m)))
    if F.n == F.m == 2 and len(set(values)) == 4:
        check(decoder is not None)
    patch = section(F)
    for k in range(1 << len(patch)):
        check(F.value(compose(k, [h for _, h in patch])) ==
              F.constant ^ compose(k, [a for a, _ in patch]))
    counts = Counter()
    for y in range(1 << F.m):
        status, x, _ = solve(F, y)
        if status == "SAT":
            check(values[x] == y)
        elif status == "UNSAT":
            check(y not in values)
        else:
            check(status == "OUTSIDE" and x is None)
        allowed = affine_fiber_bound(F, y)
        presentation = flat_presentation(F, y, (F.n+F.m+1)**2)
        if presentation is not None:
            for i, actual in enumerate(values):
                check((actual == y) ==
                      all(any((v & i).bit_count() % 2 == b for v,b in c) for c in presentation))
        if allowed is None:
            check(y not in values)
        else:
            p, ds = allowed
            space = {p ^ compose(k, ds) for k in range(1 << len(ds))}
            check(all(x in space for x, z in enumerate(values) if z == y))
        counts[status] += 1
    return counts


def maps():
    exhaustive, random_counts = Counter(), Counter()
    for a, b, c, d in product(range(4), repeat=4):
        exhaustive.update(check_map(QuadraticMap(2, 2, a, [b, c], {(0, 1): d})))
    rng = Random(9112)
    for _ in range(90):
        n, m = rng.randrange(1, 6), rng.randrange(1, 4)
        F = QuadraticMap(n, m, rng.randrange(1 << m), [rng.randrange(1 << m) for _ in range(n)],
                         {p: rng.randrange(1 << m) for p in combinations(range(n), 2)})
        random_counts.update(check_map(F))
    return dict(exhaustive=exhaustive, seeded=random_counts)


def mix(n, seed):
    cols, rng = [1 << i for i in range(n)], Random(seed)
    for _ in range(7*n):
        i, j = rng.sample(range(n), 2)
        cols[i] ^= cols[j]
    return cols


def cube_products():
    field = BinaryField(8)
    cube = [field.mul(x, field.mul(x, x)) for x in range(8)]
    check(len(set(cube)) == 8)
    check(all((cube[z] ^ cube[z ^ u] ^ cube[z ^ v] ^ cube[z ^ u ^ v]) != 0
              for z in range(8) for u, v in combinations(range(1, 8), 2)))
    results = []
    for r, free in ((1, 0), (3, 4), (5, 0)):
        n, m = 3*r+free, 3*r
        A, B = mix(n, 12+r), mix(m, 41+r)
        def mapping(x):
            u = compose(x ^ 1, A)
            w = sum(cube[(u >> (3*i)) & 7] << (3*i) for i in range(r))
            return compose(w, B) ^ 3
        F = QuadraticMap.interpolate(n, m, mapping)
        decoder = quadratic_decoder(F)
        check(decoder is not None)
        # Tests can exhaust these targets; decoder construction only needs degree four.
        for y in range(1 << m):
            check(mapping(decoder.value(y)) == y)
        patch = section(F)
        check(len(patch) <= r)
        on_patch = {F.constant ^ compose(k, [a for a, _ in patch]) for k in range(1 << len(patch))}
        sampled = {mapping(x) for x in small_masks(n, 4)}
        y = next((v for v in range(1 << m) if v not in on_patch | sampled),
                 next(v for v in range(1 << m) if v not in on_patch))
        status, witness, stats = solve(F, y)
        bound = affine_fiber_bound(F, y)
        check(status == "SAT" and mapping(witness) == y and bound is not None and len(bound[1]) == free)
        results.append(dict(blocks=r, free_bits=free, affine_patch_rank=len(patch),
                            necessary_uniform_affine_patches=4**r, recovered_fiber_dimension=len(bound[1]),
                            recovery_rounds=stats["restrictions"], all_decoded_targets=1<<m))
    return results


def triangular():
    results = []
    for levels in (2, 3, 4):
        leaves = 1 << levels
        n = 2*leaves-1
        A, B = mix(n, 31+n), mix(n, 55+n)
        def mapping(x):
            z = compose(x, A)
            out = z
            for j in range(leaves-1):
                out ^= (((z >> (2*j+1)) & (z >> (2*j+2))) & 1) << j
            return compose(out, B)
        F = QuadraticMap.interpolate(n, n, mapping)
        witness = (1 << n)-1
        status, x, stats = solve(F, mapping(witness))
        check((status, x) == ("SAT", witness))
        if levels <= 3:
            check(quadratic_decoder(F) is None)
        results.append(dict(inputs=n, inverse_degree_at_least=leaves, restrictions=stats["restrictions"]))
    return results


def high_rank():
    result = []
    for m in (1, 2, 3, 4):
        pairs_per_output = m*(m-1)+1
        n = 2*m*pairs_per_output
        ps = {(2*j, 2*j+1): 1 << (j // pairs_per_output) for j in range(n//2)}
        F = QuadraticMap(n, m, 0, [0]*n, ps)
        patch = section(F)
        check(len(patch) == m)
        images = {F.value(compose(k, [h for _, h in patch])) for k in range(1 << m)}
        check(images == set(range(1 << m)))
        result.append(dict(inputs=n, outputs=m, minimum_polar_rank=2*pairs_per_output,
                           simultaneously_recovered_targets=len(images)))
    return result


def signed_inputs():
    rng, counts = Random(499), Counter()
    for _ in range(60):
        n = rng.randrange(1, 5)
        signed = [[rng.choice((-1, 1))*rng.randint(1, n) for _ in range(rng.randrange(1, 4))]
                  for _ in range(rng.randrange(1, 6))]
        cs = [[(1 << (abs(lit)-1), int(lit > 0)) for lit in c] for c in signed]
        F = compile_clauses(n, cs)
        models = {x for x in range(1 << n) if all(any(bool(x >> (abs(l)-1) & 1) == (l > 0)
                                                      for l in c) for c in signed)}
        lift_counts = Counter(x % (1 << n) for x in range(1 << F.n) if F.value(x) == 0)
        check(lift_counts == Counter({x: 1 for x in models}))
        s, x, _ = solve_clauses(n, cs)
        check(s == "OUTSIDE" or ((s == "SAT" and x in models) if models else (s, x) == ("UNSAT", None)))
        counts[s] += 1
    rows = (5,26,27,22,15)
    status, x, _ = solve_clauses(5, [[(1 << i,0),(r,0)] for i,r in enumerate(rows)]+[[(3,1)]])
    check(status == "OUTSIDE" or (status == "SAT" and x in (14,21,22)))
    return dict(seeded=counts, old_probe=[status,x])


def crossing_case():
    pairs = {(0,1):1, (0,2):2, (0,3):2, (1,3):2, (2,3):2}
    local = QuadraticMap(4, 2, 0, [0]*4, pairs)
    truth = [x for x in range(16) if local.value(x) == 2]
    ps = {(4*k+i,4*k+j): a << (2*k) for k in range(3) for (i,j),a in pairs.items()}
    ps.update({(0,4):64, (5,8):64, (3,9):64})
    F = QuadraticMap(12, 7, 0, [0]*12, ps)
    s, _, stat = algebraic_search(F, 42)
    result, x, complete = solve(F, 42)
    actual = [x for x in range(1<<12) if F.value(x) == 42]
    check(s == "OUTSIDE" and len(truth) == 5 and len(actual) == 57 and min(x.bit_count() for x in actual) > 4)
    check(result == "SAT" and x in actual)
    for i in range(10):
        edge = (i, i+10)
        ps[edge] = ps.get(edge, 0) ^ 128
    G = QuadraticMap(20, 8, 0, [0]*20, ps)
    lifted_status, lifted, mixed = solve(G, 170)
    check(lifted_status == "SAT" and G.value(lifted) == 170 and mixed["deferred"] == 1)
    return dict(target=42, witness=x, models=len(actual), algebraic_status=s, combined_status=result,
                converted_flats=complete["conversion"], elimination=complete["elimination"],
                section_rank=stat["last_section_rank"], stalled_character=stat["stalled_character"],
                stalled_polar_rank=stat["stalled_polar_rank"], mixed_rank_target=170,
                mixed_rank_witness=lifted, safe_slice_codimension=mixed["safe_slice_codimension"])


def projected_inner_products():
    result = []
    for r in (1, 2, 3):
        signed = []
        for i in range(r):
            a, b, p = 1+i, 1+r+i, 1+2*r+i
            signed += [[-p,a], [-p,b], [p,-a,-b]]
        acc = 1+2*r
        for i in range(1, r):
            p, z = 1+2*r+i, 3*r+i
            signed += [[acc,p,-z], [acc,-p,z], [-acc,p,z], [-acc,-p,-z]]
            acc = z
        signed.append([acc])
        good = {x & ((1 << (2*r))-1) for x in range(1 << (4*r-1))
                if all(any(bool(x >> (abs(l)-1) & 1) == (l > 0) for l in c) for c in signed)}
        wanted = {x for x in range(1 << (2*r)) if (x & (x >> r) & ((1 << r)-1)).bit_count() % 2}
        check(good == wanted)
        bad = (1 << (2*r))-len(good)
        check(bad == (1 << (2*r-1))+(1 << (r-1)))
        result.append(dict(r=r, forbidden_boundary_points=bad,
                           necessary_affine_flats=(bad+(1<<r)-1)//(1<<r)))
    return result


def guarded_fixture():
    local = {(0,1):1, (0,2):2, (0,3):2, (1,3):2, (2,3):2}
    pairs = {(4*k+i,4*k+j): a << (2*k) for k in range(3) for (i,j),a in local.items()}
    pairs.update({(0,4):64, (5,8):64, (3,9):64})
    small = QuadraticMap(12,7,0,[0]*12,pairs)
    anchor = 5612890
    masks = [1,8,4,3,32,64,16,512,1024,256,4096,32768,16384,12288,131072,262144,
             65536,2097152,4194304,1048576,128,2048,524288,8388608]
    def mapping(x):
        u = anchor ^ x
        bit = sum((u & a).bit_count()*(u & b).bit_count()
                  for a,b in zip(masks[:12], masks[12:])) % 2
        return small.value(x & 4095) | (small.value(x >> 12) << 7) | (bit << 14)
    target = 42 | (42 << 7) | (1 << 14)
    G = QuadraticMap.interpolate(24,15,mapping)
    return G, target, anchor, small, mapping


def guarded_miss():
    G, target, anchor, small, mapping = guarded_fixture()
    status, _, stats = _solve_before_guarded_projection(G, target)
    known = 6051162
    check(mapping(known) == G.value(known) == target and status == "OUTSIDE")
    low = QuadraticMap.interpolate(24,14,lambda x: mapping(x) & 16383)
    cs = flat_presentation(low, target & 16383, 1600)
    low_status, w, _ = solve_flats(24, cs)
    check(low_status == "SAT" and w == anchor)
    guards = [next(v for v,b in c if (v & w).bit_count() % 2 == b) for c in cs]
    safe = kernel(24, guards)
    check(len(safe) == 4 and all(mapping(w ^ compose(i,safe)) == (target & 16383)
                                 for i in range(1 << len(safe))))
    return dict(inputs=24, outputs=15, certified_witness=known, target=target, status=status,
                guard_codimension=stats["safe_slice_codimension"], inspected_safe_slice=1<<len(safe),
                deferred=stats["deferred"])


if __name__ == "__main__":
    print(json.dumps(dict(maps=maps(), products=cube_products(), high_rank=high_rank(),
                          triangular=triangular(), signed=signed_inputs(), crossing=crossing_case(),
                          projected_inner_products=projected_inner_products(),
                          guarded_miss=guarded_miss()), indent=2))
