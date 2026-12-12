"""Independent finite checks for the random restriction and phase-weight arguments."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

from phase_cover import ZERO, ONE, certificate, forbidden, greedy, fit, packing, valid
from quadratic_witness import QuadraticMap
from check_phase_cover import explicit
from check_decoder_loss import phase_sum


def span(rows):
    seen = {0}
    for v in rows:
        seen |= {x ^ v for x in seen}
    return seen


def restrict():
    # Exhaust the noise and address distribution for two edges. The row
    # coefficients on data are fixed, but the affine offset may vary by address.
    rng = Random(21179)
    n = 2
    cases = severe = different = sparse = 0
    for _ in range(24):
        rows = [rng.getrandbits(4*n) for _ in range(rng.randrange(1, 10))]
        W = span(rows)
        for coin in product(range(2), repeat=n):
            A = sum(3 << (4*j+2*p) for j, p in enumerate(coin))
            B = 255 ^ A
            primary = {v for v in W if not v & B}
            other = {v for v in W if not v & A}
            for i in range(n):
                flip = A ^ (15 << (4*i))
                ratio = Fraction(len(primary) * len([v for v in W if not v & flip]),
                                 len(other) * len([v for v in W if v & flip == v]))
                assert Fraction(1, 16) <= ratio <= 16
            heavy = 0
            for j0, j1 in product(range(2), repeat=n):
                J = (1 << (2*coin[0]+j0)) | (1 << (4+2*coin[1]+j1))
                averaged = {v for v in primary if v & J == v}
                projected = {v & J for v in W}
                different += int(averaged != projected)
                if J in averaged:
                    heavy += 1
                offset = rng.randrange(256)
                solution = [x for x in range(256)
                            if all(((offset ^ x) & v).bit_count() % 2 == 0 for v in rows)]
                slices = {x & ~J for x in solution}
                assert len(slices)*len(other) <= 64
                # For the projected support argument, each selected coordinate
                # that is touched by any normal can destroy at most one constraint.
                support = 0
                for w in rows:
                    support |= w
                assert len(slices)*len(W) == 64*len(projected)
                assert len(projected) <= 1 << (support & J).bit_count()
                sparse += int(support.bit_count() <= 2*(len(W).bit_length()-1))
                for z in slices:
                    live = [x & J for x in solution if x & ~J == z]
                    freqs = {s for s in range(256) if s & J == s and
                             sum((-1)**((s & x).bit_count()) for x in live)}
                    assert freqs == projected
                means = {s for s in range(256) if s & J == s and
                         sum((-1)**((s & x).bit_count()) for x in solution)}
                assert means == averaged
                cases += 1
            assert heavy <= len(primary)-1
            severe += heavy
    assert different > 0
    return dict(address_trials=cases, high_frequency=severe, unequal_spectra=different,
                sparse=sparse)


def dual():
    # Build a Walsh pairing on K4 and test arbitrary low-degree affine cells.
    edges = list(combinations(range(4), 2))
    star = [sum(1 << j for j, e in enumerate(edges) if i in e) for i in range(4)]
    H = {0: 1, **{s: (-1 if i == 0 else 1) for i, s in enumerate(star)}}
    test = [sum(c*(-1)**((x & s).bit_count()) for s, c in H.items()) for x in range(64)]
    assert sum(test) == 64 and sum(x*x for x in test) == 64*len(H)
    count = 0
    for i, s in enumerate(star):
        for t in range(64):
            for b in (0, 1):
                active = [x for x in range(64) if
                          ((x & s).bit_count() % 2 != int(i == 0)) and
                          (x & t).bit_count() % 2 == b]
                if active and max(v.bit_count() for v in span([s, t])) < 4:
                    assert sum(test[x] for x in active) == 0
                    count += 1
    return count


def phase_weight():
    # Direct correlation of one cubic with all 128 quadratics, and
    # a sample of coupled quadratics on two and three cubic blocks.
    rng = Random(81377)
    checks = 0
    for r in (1, 2, 3):
        mons = [v for v in range(1 << (3*r)) if v.bit_count() <= 2]
        signs = [(-1)**sum((x >> (3*i) & 7) == 7 for i in range(r))
                 for x in range(1 << (3*r))]
        for mask in (range(128) if r == 1 else [rng.getrandbits(len(mons)) for _ in range(64)]):
            q = [v for i, v in enumerate(mons) if mask >> i & 1]
            corr = sum(z*(-1)**sum(x & v == v for v in q) for x, z in enumerate(signs))
            assert abs(corr) <= 6**r
            checks += 1
    # Exact hypergeometric sum for one balanced cut and one matching.
    rho = Fraction(3, 4)
    for n in range(1, 31):
        for a in range(n//2+1):
            avg = sum(comb(a, j)*comb(n-a, a-j)*rho**(n-2*a+2*j)
                      for j in range(a+1))/comb(n, a)
            assert avg**2 <= Fraction(25, 32)**n
    rate = 4*Fraction(25, 32)**6
    assert rate < 1
    return dict(correlations=checks, rate=str(rate))


def transfer():
    # A minimal contradiction and its three-copy disjunction. Product
    # certificates, for which quadratic phases remain quadratic.
    f = forbidden(1, [(1,), (-1,)])
    proof = certificate(1, f, [([(0, ()), (1, ())], ONE)])
    cube = [(1, ((), ZERO))]
    for i in range(3):
        cube = [(a*b, (g+tuple((v << i, d) for v, d in h),
                       p ^ frozenset(v << i for v in q)))
                for a, (g, p) in cube for b, (h, q) in proof]
    assert all(explicit(x, cube) == 1 for x in range(8))
    # The unique miss from the earlier compiler, now as flats.
    pairs = [(2, 7), (2, 3), (6, 2), (7, 1), (1, 6)]
    flats = [tuple((a, 217 >> (2*i+j) & 1) for j, a in enumerate(g))
             for i, g in enumerate(pairs)]
    status, x, _ = greedy(3, flats, 6, 2)
    assert status == "SAT" and x == 2
    # Both polarities of the 128-leaf tree on the controls.
    tree = []
    for word in range(128):
        j, path = 1, []
        for i in range(7):
            bit = word >> i & 1
            path.append((1 << (j-1), bit))
            j = 2*j+bit
        tree.append(tuple(path))
    cells = packing(127, tree, [(i, ()) for i in range(128)])
    assert fit(127, [(f, ZERO) for f in cells])[2] == 0
    assert fit(127, [(f, ZERO) for f in cells[:-1]+cells[:1]])[2] == 1 << 120
    # The older full-affine-span quadratic target has a model. No sum
    # of its violated-equation indicators can reduce total error below 72.
    rng = Random(40)
    n, m = 24, 18
    F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                     {p: rng.getrandbits(m) for p in combinations(range(n), 2)})
    target = F.value(rng.getrandbits(n))
    forms = []
    for j in range(m):
        q = {0} if (F.constant ^ target) >> j & 1 else set()
        q |= {1 << i for i, v in enumerate(F.linear) if v >> j & 1}
        q |= {(1 << u) | (1 << v) for (u, v), c in F.pairs.items() if c >> j & 1}
        forms.append(frozenset(q))
    assert target == 211615 and F.value(11718426) == target
    # Form R for the fixed approximation (2/m) sum of violations.
    # 1-(2/m) sum indicator(Q_j=1) is the mean of the signs.
    R = Fraction(sum(phase_sum(a ^ b, n) for a in forms for b in forms), m*m)
    assert R >= 72
    return dict(product_terms=len(cube), miss=x, tree=128, dense_error=str(R))


if __name__ == "__main__":
    import json
    print(json.dumps(dict(restriction=restrict(), dual=dual(), phase=phase_weight(),
                          transfer=transfer()), sort_keys=True, indent=2))
