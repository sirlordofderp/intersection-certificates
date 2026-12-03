"""Finite independent oracles for guarded fibers, quotient obstructions and coupled targets."""
from itertools import combinations, product
import json
from random import Random

from affine_elimination import flat
from check_quadratic_witness import guarded_fixture
from guarded_projection import (_in_guard, _joint_indicator, _prepare, _private_step, _radical_characters,
                                _project_row, _row_data, _span_chart, guarded_solve,
                                intrinsic_product, product_probe)
from parity_sat import insert, reduce_row
from quadratic_witness import QuadraticMap, compose, feature, solve


def check(condition):
    if not condition:
        raise AssertionError("collective projection regression")


def violated(row, x):
    return row is not None and _in_guard(row[0], x) and bool(row[1].value(x))


def guards(n):
    cube = range(1 << n)
    out = set()
    for word in range(1, 1 << len(cube)):
        points = [x for x in cube if word >> x & 1]
        equations = []
        for v in cube:
            rhs = {(x & v).bit_count() % 2 for x in points}
            if len(rhs) == 1:
                equations.append((v, rhs.pop()))
        out.add(flat(equations))
    return sorted(out)


def scalar(n, coefficients):
    pairs = list(combinations(range(n), 2))
    return QuadraticMap(n, 1, coefficients & 1,
                        [(coefficients >> (1+i)) & 1 for i in range(n)],
                        {p: 1 for j, p in enumerate(pairs) if coefficients >> (1+n+j) & 1})


def single_rows():
    n = 3
    cube, families = range(8), guards(n)
    total = 0
    for bits in range(128):
        q = scalar(n, bits)
        for guard in families:
            row = guard, q
            truth = [violated(row, x) for x in cube]
            data = _row_data(n, guard, q)
            check((data is None) == (not any(truth)))
            for d in range(1, 8):
                stable = all(truth[x] == truth[x ^ d] for x in cube)
                check(stable == (data is None or all((m & d).bit_count() % 2 == 0 for m in data[0])))
                after = _project_row(guard, q, d)
                check(all(violated(after, x) == (truth[x] and truth[x ^ d]) for x in cube))
                total += 1
    return dict(guards=len(families), scalar_maps=128, projected_rows=total)


def flag_checks():
    rng, families = Random(27193), guards(3)
    cube = range(8)
    def translate(mask, d):
        return sum(((mask >> (x ^ d)) & 1) << x for x in cube)
    def oracle(masks):
        if all(m in (0, 255) for m in masks):
            return True
        for d in range(1, 8):
            images = [translate(m, d) for m in masks]
            if sum(a != b for a, b in zip(masks, images)) == 1:
                if oracle([a & b for a, b in zip(masks, images)]):
                    return True
        return False
    flags = hits = exits = 0
    for _ in range(320):
        rows = [(rng.choice(families), scalar(3, rng.randrange(128))) for _ in range(5)]
        masks = [sum(int(violated(row, x)) << x for x in cube) for row in rows]
        live = _prepare(3, rows)
        while (step := _private_step(3, live)) is not None:
            i, d = step
            g, q, _, _ = live.pop(i)
            after = _project_row(g, q, d)
            if after is not None:
                live.extend(_prepare(3, [after]))
        recognized = all(not normals for _, _, normals, _ in live)
        check(recognized == oracle(masks))
        flags += recognized
        models = [x for x in cube if not any(violated(row, x) for row in rows)]
        status, x, _ = guarded_solve(3, rows)
        check(status == "OUTSIDE" or (status == "SAT" and x in models) or
              (status == "UNSAT" and not models))
        hits += status == "SAT"
        exits += status == "OUTSIDE"
    return dict(cases=320, private_flags=flags, sats=hits, outside=exits)


def direction_obstruction():
    reports = []
    for r in (2, 3, 4):
        n = 2*r
        models = [x for x in range(1 << n) if (x & (x >> r) & ((1 << r)-1)).bit_count() % 2 == 0]
        count = None
        for d in range(1, 1 << n):
            pivot = d & -d
            allowed = {x ^ d if x & pivot else x for x in models}
            count = 3 * (1 << (n-3)) + (1 << (r-2))
            check(len(allowed) == count < (1 << (n-1)))
            # Every missing point satisfies every quadratic identity of these projections.
            basis = {}
            for x in allowed:
                insert(feature(x, n), 0, basis)
            check(all(not reduce_row(feature(x, n), 0, basis)[0]
                      for x in range(1 << n) if not x & pivot and x not in allowed))
        reports.append(dict(pairs=r, directions=(1 << n)-1, reachable=count))
    return reports


def collective_covers():
    # Eight signed clauses forbid every source point. Removing any one frees it.
    reports = []
    for count in (7, 8):
        guard = ((8, 1), (16, 0))  # switch on, dummy zero
        flats = []
        for word in range(count):
            literals = [(1 << j, (word >> j) & 1) for j in range(3)]
            # On the first two false-literal bits u,v, define g=u*v by
            # excluding (u=0,g=1) and (u=1,g+v=1); repeat for the third bit.
            acc = literals[0]
            for k, (v, b) in enumerate(literals[1:]):
                a, z = acc
                gate = 1 << (5+2*word+k)
                flats.extend([flat([(a, z^1), (gate, 1)]),
                              flat([(a, z), (gate ^ v, b)])])
                acc = (gate, 1)
            flats.append(flat([acc, (8, 1)]))
        check(all(f is not None and len(f) == 2 for f in [guard, *flats]))
        check(guard not in flats)
        def extension(x):
            bits = x
            for word in range(count):
                pair = ((x ^ word) & 3) == 0
                triple = ((x ^ word) & 7) == 0
                bits |= int(pair) << (5+2*word)
                bits |= int(triple) << (6+2*word)
            return bits
        for x in range(32):
            feasible = not any(_in_guard(f, extension(x)) for f in flats)
            check(feasible == (not (x & 8) or (x & 7) >= count))
        check(not _in_guard(guard, extension(0)) and not any(_in_guard(f, extension(0)) for f in flats))
        reports.append(dict(clauses=count, target_redundant=count == 8,
                            distinct_forbidden=len(set(flats))))
    one = scalar(2, 1)
    points = [(((1, x & 1), (2, x >> 1)), one) for x in range(4)]
    s, _, stats = guarded_solve(2, points)
    check(s == "UNSAT" and stats["switches"] == 1)
    return dict(controlled_covers=reports, incomparable_point_cover=stats)


def all_subspace_projections(r):
    """Enumerate each reduced-echelon direction space once, in every dimension."""
    n = 2*r
    q = [((x & (x >> r)) & ((1 << r)-1)).bit_count() % 2 for x in range(1 << n)]
    total = isotropic = proper = 0
    for k in range(n+1):
        for pivots in combinations(range(n), k):
            free = [i for i in range(n) if i not in pivots]
            slots = [(j, f) for j, pivot in enumerate(pivots) for f in free if f < pivot]
            representatives = [compose(x, [1 << i for i in free]) for x in range(1 << len(free))]
            for pattern in range(1 << len(slots)):
                basis = [1 << i for i in pivots]
                for bit, (j, f) in enumerate(slots):
                    if pattern >> bit & 1:
                        basis[j] |= 1 << f
                group = [compose(a, basis) for a in range(1 << k)]
                iso = all(q[u ^ v] == q[u] ^ q[v] for u, v in combinations(basis, 2))
                bad = [int(all(q[x ^ h] for h in group)) for x in representatives]
                total += 1
                isotropic += iso
                if not iso or k == r:
                    check(not any(bad))
                    continue
                s = r-k
                check(sum(bad) == (2**s-1) * 2**(s-1))
                coefficients = bad.copy()
                for j in range(len(free)):
                    for x in range(len(bad)):
                        if x >> j & 1:
                            coefficients[x] ^= coefficients[x ^ (1 << j)]
                check(max(x.bit_count() for x, coeff in enumerate(coefficients) if coeff) == k+2)
                # Vanishing on every allowed point forces vanishing on some
                # forbidden point for *any number* of equations of degree <= k+1.
                monomials = [x for x in range(len(bad)) if x.bit_count() <= k+1]
                features = [sum(int((x & m) == m) << i for i, m in enumerate(monomials))
                            for x in range(len(bad))]
                piv = {}
                for x, val in enumerate(bad):
                    if not val:
                        insert(features[x], 0, piv)
                check(any(val and not reduce_row(features[x], 0, piv)[0] for x, val in enumerate(bad)))
                proper += 1
    return dict(pairs=r, subspaces=total, isotropic=isotropic, nonempty_boundaries=proper)


def joint_oracles():
    rng, counts = Random(33701), dict(SAT=0, UNSAT=0)
    pairs = list(combinations(range(6), 2))
    for _ in range(180):
        F = QuadraticMap(6, 3, rng.randrange(8), [rng.randrange(8) for _ in range(6)],
                         {p:rng.randrange(8) for p in pairs})
        target = rng.randrange(8)
        fibers = [[x << (2*i) for x in rng.sample(range(4), rng.randrange(1, 5))] for i in range(3)]
        expected = {sum(parts) for parts in product(*fibers) if F.value(sum(parts)) == target}
        status, x, _ = _joint_indicator(F, target, fibers, 10000)
        check((status == "SAT" and x in expected) or (status == "UNSAT" and not expected))
        counts[status] += 1
        global_models = {z for z in range(64) if F.value(z) == target}
        for s, w, _ in (product_probe(F, target),
                        _span_chart(F, target, [range(3), range(3, 6)], 10000)):
            check((s == "SAT" and w in global_models) or (s == "UNSAT" and not global_models))
        s, w, _ = intrinsic_product(F, target)
        check(s == "OUTSIDE" or (s == "SAT" and w in global_models) or
              (s == "UNSAT" and not global_models))
    # All 2k blocks must move, yet the target indicator is a single monomial.
    k = 32
    F = QuadraticMap(2*k,k,0,[0]*(2*k),{(2*i,2*i+1):1<<i for i in range(k)})
    status, x, peak = _joint_indicator(F,(1<<k)-1,[[0,1<<i] for i in range(2*k)],20000)
    check(status == "SAT" and x == (1<<(2*k))-1 and peak == 1)
    # A unique half-weight solution has 2^(n/2) terms in the base-zero chart.
    n = 16
    full = (1 << n)-1
    G = QuadraticMap(n,n,0,[full ^ (1<<i) for i in range(n)],{})
    target = G.value((1<<(n//2))-1)
    s, _, _ = _joint_indicator(G,target,[[0,1<<i] for i in range(n)],150)
    check(s == "OUTSIDE")
    return dict(random_counts=counts, simultaneous_targets=k, required_changes=2*k,
                sparse_peak=peak, capped_dense_chart=s)


def stress_targets():
    F, target, base, _, _ = guarded_fixture()
    s, x, st = solve(F, target)
    check(s == "SAT" and F.value(x) == target and st["product_probe"]["block_sizes"] == [12,12])
    # The second dense row asks for the opposite of its value at this first recovered witness.
    masks = [1,8,4,3,32,64,16,512,1024,256,4096,32768,16384,12288,131072,262144,
             65536,2097152,1048576,8388608,128,2048,524288,4194304]
    def two(x):
        u = x ^ base
        bit = sum((a & u).bit_count()*(b & u).bit_count()
                  for a,b in zip(masks[:12],masks[13:]+masks[12:13])) % 2
        return F.value(x) | (bit << 15)
    G = QuadraticMap.interpolate(24,16,two)
    check(G.value(x) != target and product_probe(G,target)[0] == "OUTSIDE")
    s, y, pair = solve(G,target)
    check(s == "SAT" and two(y) == target and pair["joint_product"]["local_models"] == [5]*6)
    # An invertible output shear and affine input transformation conceal the two domains.
    def shear(a):
        return a ^ ((a >> 15) * 32767)
    rng = Random(193)
    cols = [1<<i for i in range(24)]
    for _ in range(144):
        i,j = rng.sample(range(24),2)
        cols[i] ^= cols[j]
    shift = 5728493
    def mixed(z):
        return shear(two(compose(z,cols) ^ shift))
    H = QuadraticMap.interpolate(24,16,mixed)
    s, z, hidden = solve(H, shear(target))
    check(s == "SAT" and mixed(z) == shear(target) and two(compose(z,cols)^shift) == target)
    s, zx, chart = intrinsic_product(H,shear(target))
    check(s == "SAT" and mixed(zx) == shear(target) and chart["local_models"] == [57,57])
    rows = [35083,45256,34673,42175,48278,43907,39947,35229,44795,32957,39261,
            36570,47882,39429,16384,32768]
    basis = {}
    for row in rows:
        insert(row, 0, basis)
    check(len(basis) == 16)
    def remap(a):
        return sum(((row & a).bit_count() % 2) << j for j,row in enumerate(rows))
    def remixed(v):
        return remap(two(compose(v, cols) ^ shift))
    J = QuadraticMap.interpolate(24, 16, remixed)
    rs, rz, counters = solve(J, remap(target))
    check(rs == "SAT" and two(compose(rz, cols)^shift) == target and remixed(rz) == remap(target))
    check("radicals" in counters["joint_product"])
    return dict(first_target=target, first_witness=x, first_probe=st["product_probe"],
                second_target=target, second_witness=y, joint=pair["joint_product"],
                hidden_witness=z, hidden_original_witness=compose(z,cols)^shift,
                hidden_chart=chart, hidden_path=hidden.get("joint_product"),
                dense_output_chart=counters["joint_product"]["radicals"], dense_output_witness=rz)


def dense_obstruction():
    rng = Random(40)
    n, m = 24, 18
    F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                     {p:rng.getrandbits(m) for p in combinations(range(n),2)})
    witness = rng.getrandbits(n)
    target = F.value(witness)
    # Evaluate the written ANF independently of QuadraticMap.value.
    raw = F.constant
    for i, a in enumerate(F.linear):
        if witness >> i & 1:
            raw ^= a
    for (i,j), a in F.pairs.items():
        if (witness >> i) & (witness >> j) & 1:
            raw ^= a
    check(raw == target == 211615 and witness == 11718426)
    status, point, stats = solve(F, target)
    check(status == "OUTSIDE" and point is None)
    chars, width, skipped = _radical_characters(F)
    def rank(char):
        rows = [0]*n
        for (i,j), a in F.pairs.items():
            if (a & char).bit_count() % 2:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        pivots = {}
        for row in rows:
            insert(row, 0, pivots)
        return len(pivots)
    ranks = sorted(map(rank, chars))
    check(skipped == 0 and len(ranks) == 3 and min(ranks) >= width)
    return dict(seed=40, variables=n, outputs=m, witness=witness, target=target,
                status=status, solver=stats, probe_dimension=width,
                skipped_directions=skipped, ranks_of_candidates=ranks)


if __name__ == "__main__":
    print(json.dumps(dict(single_rows=single_rows(), flags=flag_checks(),
                          geometry=direction_obstruction(), all_subspaces=[all_subspace_projections(r) for r in (2, 3)],
                          covers=collective_covers(), joint=joint_oracles(),
                          regressions=stress_targets(), open_case=dense_obstruction()), indent=2))
