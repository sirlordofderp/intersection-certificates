"""Replay isolation, witness recovery, and two growing optimal-face families."""
from itertools import product
import json

from face_probe import isolate_weights, prime_above, search, search_coordinate_faces


def check(ok):
    if not ok:
        raise AssertionError("face isolation check failed")


def models(rows, probe):
    return [x for x in range(1 << len(rows))
            if (x & probe).bit_count() % 2 and
            all(not (x >> i & 1) or (x & row).bit_count() % 2 == 0
                for i, row in enumerate(rows))]


def price(x, weights):
    return sum(w for i, w in enumerate(weights) if x >> i & 1)


def generic_checks():
    checks = 0
    for mask in range(1, 256):
        family = [x for x in range(8) if mask >> x & 1]
        for cost in ([1, 1, 1], [0, 2, 1], [0, 0, 0]):
            low = min(price(x, cost) for x in family)
            face = {x for x in family if price(x, cost) == low}
            # Pair count bounds the distinct directions even without a hull algorithm.
            D = len(face)*(len(face)-1)//2
            q = prime_above(2*D)
            isolated = False
            for t in range(q):
                w = isolate_weights(cost, q, t)
                best = min(price(x, w) for x in family)
                minima = {x for x in family if price(x, w) == best}
                check(minima <= face)
                isolated |= len(minima) == 1
            check(isolated)
            checks += 1
    return checks


def graph_cases():
    counts = {"sat": 0, "empty": 0}
    for n in range(3):
        for rows in product(range(1 << n), repeat=n):
            for probe in range(1 << n):
                odd = models(rows, probe)
                smallest = sum(x.bit_count() == min(map(int.bit_count, odd)) for x in odd)
                bound = smallest*(smallest-1)//2
                status, x = search(rows, probe, bound)
                if odd:
                    check(status == "SAT" and x in odd)
                    counts["sat"] += 1
                else:
                    check(status in ("NO_MODEL", "NO_HIT") and x is None)
                    counts["empty"] += 1
    return counts


def order_three():
    # At a fixed cardinality among three bits there are at most three models.
    # A bound of three directions therefore applies to every matrix and probe.
    q = prime_above(6)
    weights = [isolate_weights((1, 1, 1), q, t) for t in range(q)]
    counts = {"positive": 0, "empty": 0, "full_search_sample": 0}
    for index, rows in enumerate(product(range(8), repeat=3)):
        for probe in range(8):
            odd = models(rows, probe)
            if odd:
                check(any(len([s for s in odd if price(s, w) == min(price(x, w) for x in odd)]) == 1
                          for w in weights))
            counts["positive" if odd else "empty"] += 1
            if (8*index+probe) % 119 == 0:
                status, x = search(rows, probe, 3)
                check((status == "SAT" and x in odd) if odd else
                      (status in ("NO_MODEL", "NO_HIT") and x is None))
                counts["full_search_sample"] += 1
    return counts


def layers(d, pyramid):
    # Every selected vertex requires an odd number of selected successors.
    if pyramid:
        left = [[1]] + [[3+3*i, 4+3*i] for i in range(d)]
        right = [[2]] + [[5+3*i] for i in range(d)]
        branches = [left, right]
        n = 3+3*d
    else:
        branches = [[[1+2*i, 2+2*i] for i in range(d)]]
        n = 1+2*d
    rows = [1 << j for j in range(n)]
    for branch in branches:
        rows[0] |= sum(1 << j for j in branch[0])
        for group, after in zip(branch, branch[1:]+[[0]]):
            targets = sum(1 << j for j in after)
            for i in group:
                rows[i] |= targets
    vertices = [{1 + sum(1 << v for v in path) for path in product(*branch)}
                for branch in branches]
    return rows, vertices


def geometric_families():
    result = []
    for d in range(1, 6):
        cube, (base,) = layers(d, False)
        check(set(models(cube, 1)) == base and len(base) == 1 << d)
        status, witness = search(cube, 1, d)
        check(status == "SAT" and witness in base)
        pyramid, (left, right) = layers(d, True)
        actual = models(pyramid, 1)
        minimum = min(map(int.bit_count, actual))
        face = {x for x in actual if x.bit_count() == minimum}
        apex, = right
        check(face == left | right)
        for x in left:
            # A nonnegative linear functional exposes precisely this pair.
            outside = ((1 << len(pyramid))-1) ^ (x | apex)
            check({y for y in face if not (y & outside)} == {apex, x})
        refined_status, refined_witness = search_coordinate_faces(pyramid, 1, 0)
        check(refined_status == "SAT" and refined_witness in actual)
        result.append(dict(layers=d, cube_minima=len(base), cube_directions=d,
                           pyramid_exposed_apex_edges=len(left), coordinate_search_hit=True))
    return result


def two_modules():
    """Glue two return arcs to the other module's anchor, making one strong block."""
    result = []
    for d in (1, 2):
        module, (base, right) = layers(d, True)
        width = len(module)
        rows = []
        for b in range(2):
            for j, row in enumerate(module):
                lifted = row << (b*width)
                if j != 0 and row & 1:
                    lifted ^= (1 << (b*width)) | (1 << ((1-b)*width))
                rows.append(lifted)
        actual = models(rows, 1)
        smallest = min(map(int.bit_count, actual))
        face = {x for x in actual if x.bit_count() == smallest}
        one = base | right
        check(face == {x | (y << width) for x in one for y in one})
        for i in range(2*width):
            for bit in (0, 1):
                side = {x for x in face if (x >> i & 1) == bit}
                if side:
                    other = {x >> width if i < width else x & ((1 << width)-1) for x in side}
                    check(other == one)
        result.append(dict(layers=d, vertices=2*width, minimum_models=len(face)))
    return result


if __name__ == "__main__":
    rows, probe = (5, 26, 27, 22, 15), 3
    status, witness = search(rows, probe, 3)
    check(status == "SAT" and witness in models(rows, probe))
    print(json.dumps(dict(finite_families_and_costs=generic_checks(),
                          exhaustive_blocks=graph_cases(), order_three=order_three(),
                          previous_collision_witness=witness,
                          layered_families=geometric_families(),
                          two_modules=two_modules()), indent=2))
