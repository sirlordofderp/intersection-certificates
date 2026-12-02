"""Replay the branch-elimination pilot on the single-block order-four fallback."""
from collections import Counter
from itertools import product
import json

from rainbow_probe import dependency_components
from selector_probe import _fixed_basis, _simplify, geodesic_probe


def odd_models(rows, probe):
    """Direct truth table for the models satisfying the supplied parity test."""
    return {x for x in range(1 << len(rows)) if (probe & x).bit_count() % 2
            and all(not (x >> j & 1) or (row & x).bit_count() % 2 == 0
                    for j, row in enumerate(rows))}


def drop(mask, i):
    return (mask & ((1 << i) - 1)) | ((mask >> (i + 1)) << i)


def lift(mask, i, bit):
    low = mask & ((1 << i) - 1)
    return low | (bit << i) | ((mask ^ low) << 1)


def split(rows, probe, i):
    if not (rows[i] >> i & 1) or not (probe >> i & 1):
        raise ValueError("the pilot uses a probed coordinate with diagonal one")
    u = drop(rows[i], i)
    others = [row for j, row in enumerate(rows) if j != i]
    m = [drop(row, i) for row in others]
    b = drop(probe, i)
    updated = [r ^ u if (old >> i & 1) else r for r, old in zip(m, others)]
    zero = {lift(z, i, 0) for z in odd_models(m, b)}
    tight = {lift(z, i, (u & z).bit_count() % 2) for z in odd_models(updated, b ^ u)}
    return zero, tight


def main():
    counts = Counter()
    outcomes = {(False, False): "neither", (True, False): "zero_only",
                (False, True): "tight_only", (True, True): "both"}
    for rows in product(range(16), repeat=4):
        options = [_simplify((row,), 1 << i) for i, row in enumerate(rows)]
        adjacency = [group[0] if group else 0 for group in options]
        if len(dependency_components(adjacency)) != 1 or _fixed_basis(options) is not None:
            continue
        for probe in range(1, 16):
            if geodesic_probe(options, probe) is not None:
                continue
            i = (probe & -probe).bit_length() - 1
            zero, tight = split(rows, probe, i)
            if zero | tight != odd_models(rows, probe):
                raise ArithmeticError((rows, probe, i))
            counts[outcomes[bool(zero), bool(tight)]] += 1
    expected = dict(both=690, zero_only=368, tight_only=2302, neither=13398)
    if dict(counts) != expected:
        raise ArithmeticError(counts)
    print(json.dumps(dict(sorted(counts.items())), indent=2))


if __name__ == "__main__":
    main()
