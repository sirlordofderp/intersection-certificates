"""Independent truth-table, exterior-rank and joint-recovery checks."""
from itertools import combinations, product
from math import comb
from random import Random
import json

from target_cover import TargetCover, missing_targets
from shared_targets import couple, avoid_flats


def span(vectors):
    seen = {0}
    for v in vectors:
        seen.update([x ^ v for x in seen])
    return seen


def rank(words):
    rows = {}
    for x in words:
        while x:
            i = x & -x
            if i not in rows:
                rows[i] = x
                break
            x ^= rows[i]
    return len(rows)


def observations(blocks, x):
    return sum(((a & x).bit_count() % 2) << j
               for j, a in enumerate(a for b in blocks for a in b))


def passes(blocks, x, b):
    w = observations(blocks, x) ^ b
    for block in blocks:
        if not w % (1 << len(block)):
            return False
        w >>= len(block)
    return True


def compare(blocks, totals, rng):
    n = len(blocks)-2
    good = all(any(len(span(columns)) == 1 << n for columns in product(*groups))
               for groups in combinations(blocks, n))
    try:
        a = TargetCover(blocks)
    except ValueError:
        assert not good
        totals["rejected"] += 1
        return
    assert good
    totals["accepted"] += 1
    if all(len(g) == 2 for g in blocks):
        assert len(a.leading) == comb(a.d, 2)-len(blocks)
        assert a.exceptions is not None and len(a.exceptions) <= 2*len(blocks)+3
    assert rank(a.leading) == len(a.leading)
    # Use the full truth table on each translated individual system to
    # independently derive its quadratic part by second differences.
    top = []
    points = [observations(blocks, x) for x in range(1 << n)]
    for chosen in product(*a.groups):
        mask = sum(1 << j for j in chosen)
        if len({x & mask for x in points}) != len(points):
            continue
        hits = {(x ^ mask) & mask for x in points}
        values = [int((1 << i & mask) in hits) for i in a.free]
        top.append(sum((int((((1 << a.free[i]) | (1 << a.free[j])) & mask) in hits)
                        ^ values[i] ^ values[j] ^ int(0 in hits)) << k
                       for k, (i, j) in enumerate(combinations(range(a.d), 2))))
    assert rank(top) == rank(top+a.leading) == len(a.leading)
    # Direct sum of the nonzero contributions of each block.
    reachable = {0}
    for g in a.groups:
        pieces = {a.target(sum(1 << j for j in s))
                  for k in range(1, len(g)+1) for s in combinations(g, k)}
        reachable = {u ^ v for u in reachable for v in pieces}
    miss = []
    for t in range(1 << a.d):
        b = a.offset(t) ^ rng.choice(points)
        assert a.target(b) == t
        truth = any(passes(blocks, x, b) for x in range(1 << n))
        assert truth == (t in reachable)
        ans = a.recover(b)
        expected = any(all((w ^ b) >> j & 1 for j in s)
                       for w in points for s in a.systems)
        assert expected == (ans is not None)
        if expected:
            assert passes(blocks, ans, b)
            totals["recovered"] += 1
        else:
            miss.append(t)
            totals["sat_missed" if truth else "unsat"] += 1
    if a.exceptions is not None:
        assert miss == a.exceptions
    else:
        totals["cubic_open"] += 1


def families():
    rng = Random(131)
    totals = dict(accepted=0, rejected=0, recovered=0, sat_missed=0, unsat=0, cubic_open=0)
    # Every ordered quadruple of two independent canonical options on two bits.
    for blocks in product(tuple(combinations(range(1, 4), 2)), repeat=4):
        compare(blocks, totals, rng)
    for n in range(1, 6):
        for _ in range(9):
            compare([[rng.getrandbits(n) for _ in range(2)] for _ in range(n+2)], totals, rng)
    for n in range(2, 6):
        for _ in range(4):
            compare([rng.sample(range(1, 1 << n), 2) for _ in range(n+2)], totals, rng)
    for n in range(2, 4):
        for _ in range(3):
            compare([rng.sample(range(1, 1 << n), k) for k in [3, 3]+[2]*n], totals, rng)
    return totals


def benchmark():
    # A unique missed solution, even allowing a single changed choice.
    blocks = [[2, 7], [2, 3], [6, 2], [7, 1], [1, 6]]
    cover = TargetCover(blocks)
    b = cover.offset(121)
    assert cover.recover(b) is None
    good = [x for x in range(8) if passes(blocks, x, b)]
    assert good == [2]
    u = observations(blocks, 2) ^ b
    dist = min(sum(1-(u >> j & 1) for j in row) for row in cover.systems)
    assert dist == 2
    assert couple(0, [(cover, b, [])]) is None
    return dict(blocks=blocks, target=121, offset=b, model=2, minimum_changes=dist)


def joint():
    n = 7
    e = [1 << i for i in range(n)]
    blocks = list(zip(e, e[1:]))+[e[:2], e[-2:], [(1 << n)-1, 1]]
    c = TargetCover(blocks)
    assert len(c.exceptions) == 15
    rng = Random(5021)
    systems = []
    for _ in range(n*n):
        # Random invertible affine transformations on the same control word.
        images = [1 << i for i in range(c.d)]
        for _ in range(5*c.d):
            i, j = rng.sample(range(c.d), 2)
            images[i] ^= images[j]
        columns = [c.offset(x) ^ observations(blocks, rng.getrandbits(n)) for x in images]
        # Zero deliberately misses every local list.
        raw = c.offset(rng.choice(c.exceptions)) ^ observations(blocks, rng.getrandbits(n))
        assert c.recover(raw) is None
        systems.append((c, raw, columns))
    y, xs = couple(c.d, systems)
    assert y and len(xs) == len(systems)
    for x, (_, b, columns) in zip(xs, systems):
        for j, col in enumerate(columns):
            if y >> j & 1:
                b ^= col
        assert passes(blocks, x, b)
    # A union-bound failure fixed by a pair overlap.
    assert avoid_flats(2, [((1, 0),), ((2, 0),)]) == 3
    assert avoid_flats(2, [((1, 0),), ((1, 1),)]) is None
    return dict(controls=c.d, blocks=len(systems), total_variables=c.d+n*len(systems),
                total_clauses=len(blocks)*len(systems), chosen_control=y,
                mass_numerator=len(c.exceptions)*len(systems), mass_denominator=1 << c.d)


def arbitrary_equations():
    rng = Random(815)
    closed = 0
    for _ in range(160):
        d = rng.randrange(1, 8)
        polys = [{w for w in range(1 << d) if w.bit_count() <= 2 and rng.randrange(3) == 0}
                 for j in range(rng.randrange(14))]
        zeros = missing_targets(d, polys)
        if zeros is not None:
            assert zeros == [v for v in range(1 << d)
                             if all(sum((v & w) == w for w in p) % 2 == 0 for p in polys)]
            closed += 1
    return closed


if __name__ == "__main__":
    print(json.dumps(dict(small=families(), missed=benchmark(), coupled=joint(),
                          other_cubic_closures=arbitrary_equations()), indent=2, sort_keys=True))
