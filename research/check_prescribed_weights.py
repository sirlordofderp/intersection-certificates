"""Check deterministic substitutions in the deficiency-one weighted Boolean sum.

Exact polynomial bits represent coefficients over GF(2). Truth tables in this
pilot establish a reference answer and are deliberately exponential.
"""
from collections import Counter
from itertools import product
import json

from affine_shortfall import BinaryField, combine, moment
from rainbow_probe import dependency_components
from selector_probe import _fixed_basis, _simplify, geodesic_probe


def row_options(rows):
    return [_simplify((row,), 1 << i) for i, row in enumerate(rows)]


def fixed_block(options):
    adjacency = [group[0] if group else 0 for group in options]
    return len(dependency_components(adjacency)) == 1 and _fixed_basis(options) is None


def model_terms(rows, weights):
    terms = []
    for x in range(1 << len(rows)):
        y = sum(((row & x).bit_count() % 2) << i for i, row in enumerate(rows))
        if x & y:
            continue
        weight = sum(w for i, w in enumerate(weights) if x >> i & 1)
        polynomial = 1 << weight
        for i, w in enumerate(weights):
            if y >> i & 1:
                polynomial ^= polynomial << w
        terms.append((x, polynomial))
    return terms


def probe_sum(terms, probe):
    result = 0
    for x, poly in terms:
        if (probe & x).bit_count() % 2:
            result ^= poly
    return result


def check_four():
    counts = Counter()
    for rows in product(range(16), repeat=4):
        options = row_options(rows)
        if not fixed_block(options):
            continue
        equal = model_terms(rows, (1, 1, 1, 1))
        increasing = model_terms(rows, (1, 2, 3, 4))
        for probe in range(1, 16):
            if geodesic_probe(options, probe) is not None:
                continue
            sat = any((probe & x).bit_count() % 2 for x, _ in equal)
            counts["positive" if sat else "negative"] += 1
            shared_hit = bool(probe_sum(equal, probe))
            increasing_hit = bool(probe_sum(increasing, probe))
            if (shared_hit or increasing_hit) and not sat:
                raise AssertionError((rows, probe))
            counts["equal_weights_detect"] += shared_hit
            counts["increasing_weights_detect"] += increasing_hit
    expected = dict(positive=3360, negative=13398, equal_weights_detect=3192,
                    increasing_weights_detect=3360)
    if counts != expected:
        raise AssertionError(counts)
    return dict(counts)


def check_five():
    rows, probe = (5, 26, 27, 22, 15), 3
    r = len(rows)
    options = row_options(rows)
    if not fixed_block(options) or geodesic_probe(options, probe) is not None:
        raise AssertionError("fixture left the baseline fallback")
    field = BinaryField(32)
    reports = []
    for weights in ((1, 2, 3, 4, 5), (2, 1, 3, 4, 5)):
        terms = model_terms(rows, weights)
        odd = [x for x, _ in terms if (x & probe).bit_count() % 2]
        polynomial = probe_sum(terms, probe)
        if odd != [14, 21, 22] or bool(polynomial) != (weights[0] == 2):
            raise AssertionError((weights, odd, polynomial))
        # All 32 field points, with degree at most 15. Build the original
        # occurrence-weighted forms and use the separate cofactor evaluator.
        for t in range(field.size):
            powers = [1]
            for _ in range(sum(weights)):
                powers.append(field.mul(powers[-1], t))
            forms = [combine([(1 << i, 0), (row, 0)], [1 ^ powers[w], powers[w]], r)
                     for i, (row, w) in enumerate(zip(rows, weights))]
            forms.append(combine([(probe, 1)], [1], r))
            value = 0
            for k, power in enumerate(powers):
                if polynomial >> k & 1:
                    value ^= power
            if moment(forms, field) != value:
                raise AssertionError((weights, t))
        reports.append(dict(weights=weights, nonzero=bool(polynomial), evaluations=field.size))
    return dict(rows=rows, probe=probe, odd_models=odd, substitutions=reports)


if __name__ == "__main__":
    print(json.dumps(dict(order_four=check_four(), order_five=check_five()), indent=2))
