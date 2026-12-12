"""Exact checks of homogeneous layers, sign classification and affine recovery."""
import json
from random import Random

from check_target_cover import passes
from signing_atlas import TargetCover, SigningAtlas, finish_layers
from target_layers import layered_zeros


def signed(scopes):
    atlas = SigningAtlas(scopes)
    cover = atlas.cover
    n = cover.n
    # Enumerate all signs through six variables using integer truth tables.
    bit = [sum(((x >> j) & 1) << x for x in range(1 << n)) for j in range(n)]
    full = (1 << (1 << n))-1
    negatives = tested = 0
    for w in range(1 << cover.N):
        models, pos = full, 0
        for row in scopes:
            ok = 0
            for j in row:
                ok |= bit[j-1] ^ (full if w >> pos & 1 else 0)
                pos += 1
            models &= ok
        negatives += int(not models)
        if n <= 4 or not models or w % 379 == 0 or w == cover.offset(cover.target(w)):
            f = [[-j if w >> k & 1 else j for k, j in zip(g, scope)]
                 for g, scope in zip(cover.groups, scopes)]
            status, x = atlas.solve(f)
            assert status == ("SAT" if models else "UNSAT")
            assert x is None if not models else models >> x & 1
            tested += 1
    assert negatives == atlas.unsat_count
    return dict(variables=n, signs=1 << cover.N, unsat=negatives, queries=tested,
                holes=len(atlas.holes), repaired=len(atlas.repairs), layers=atlas.layers)


def mixed():
    rng = Random(345231)
    closed = hit = missed = bad = rejected = 0
    for n in (1, 2, 3, 4):
        for _ in range(9):
            blocks = [[rng.getrandbits(n) for _ in range(w)] for w in [4, 3]+[2]*n]
            try:
                c = TargetCover(blocks)
            except ValueError:
                rejected += 1
                continue
            finish_layers(c)
            closed += 1
            for t in range(1 << c.d):
                b = c.offset(t)
                x = c.recover(b)
                assert (x is None) == (t in c.exceptions)
                if x is not None:
                    assert passes(blocks, x, b)
                    hit += 1
                elif any(passes(blocks, v, b) for v in range(1 << n)):
                    missed += 1
                else:
                    bad += 1
    return dict(templates=closed, rejected=rejected, recovered=hit, sat_missed=missed, unsat=bad)


def other():
    rng = Random(37)
    for i in range(100):
        d = rng.randrange(1, 8)
        system = [{z for z in range(1 << d) if z.bit_count() <= 2 and rng.randrange(4) == 0}
                  for _ in range(rng.randrange(11))]
        got, _ = layered_zeros(d, system, d)
        assert got == [x for x in range(1 << d)
                       if all(sum((x & v) == v for v in p) % 2 == 0 for p in system)]
    return 100


def cyclic(n):
    return [(i+1, (i+1) % n+1) for i in range(n)]+[tuple(range(1, n+1, 2)),
                                                    tuple(range(2, n+1, 2))]


if __name__ == "__main__":
    examples = [signed(cyclic(n)) for n in range(3, 7)]
    examples.append(signed([(1, 1), (1, 2), (2, 2), (1, 2)]))
    # Larger run uses no truth table over the more than one billion signs.
    a = SigningAtlas(cyclic(10))
    assert a.unsat_count == 2048
    print(json.dumps(dict(exhaustive=examples, wider=mixed(), arbitrary=other(),
                          ten=dict(signs=1 << a.cover.N, unsat=a.unsat_count,
                                   layers=a.layers, repairs=len(a.repairs))),
                     sort_keys=True, indent=2))
