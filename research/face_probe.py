"""Deterministic prescribed-probe search under a bound on optimal edge directions."""
from math import isqrt

from affine_shortfall import BinaryField, combine
from residual_moment import evaluate, recover


def prime_above(bound):
    q = max(2, bound+1)
    while any(q % j == 0 for j in range(2, isqrt(q)+1)):
        q += 1
    return q


def isolate_weights(cost, prime, seed):
    stride = len(cost)*prime+1
    residue = 1
    weights = []
    for c in cost:
        weights.append(stride*c + (residue or prime))
        residue = residue * seed % prime
    return weights


def _powers(field, value, exponents):
    squares = [value]
    for _ in range(1, max(exponents).bit_length()):
        squares.append(field.mul(squares[-1], squares[-1]))
    result = []
    for exponent in exponents:
        power = 1
        for i, square in enumerate(squares):
            if (exponent >> i) & 1:
                power = field.mul(power, square)
        result.append(power)
    return result


def search(rows, probe, direction_bound, cost=None):
    """A miss excludes models only under the stated optimal-face promise.

    The default primary cost is cardinality. The solver never constructs the
    face, enumerates its vertices, or calls a face or SAT oracle.
    """
    rows = tuple(rows)
    n = len(rows)
    return _search_costs(rows, probe, direction_bound, [tuple([1]*n if cost is None else cost)])


def search_coordinate_faces(rows, probe, direction_bound):
    """Try the cardinality face and both coordinate sides at every position."""
    rows = tuple(rows)
    n = len(rows)
    costs = [(1,)*n]
    for i in range(n):
        for sign in (-1, 1):
            cost = [2]*n
            cost[i] += sign
            costs.append(tuple(cost))
    return _search_costs(rows, probe, direction_bound, costs)


def _search_costs(rows, probe, direction_bound, costs):
    n = len(rows)
    if (any(len(c) != n or any(not isinstance(v, int) or v < 0 for v in c) for c in costs)
            or not isinstance(direction_bound, int) or direction_bound < 0
            or any(not isinstance(v, int) or v < 0 or v.bit_length() > n for v in (*rows, probe))):
        raise ValueError("invalid fixed block, probe, primary cost or direction bound")
    if not probe:
        return "NO_MODEL", None
    prime = prime_above((n-1)*direction_bound)
    max_degree = (n*prime+1)*max(map(sum, costs)) + n*prime
    field = BinaryField(max_degree+1)
    clauses = [[(1 << i, 0), (row, 0)] for i, row in enumerate(rows)] + [[(probe, 1)]]
    # Visit a few points of every curve before exhausting all points of one.
    for z in range(max_degree+1):
        # At 0 and 1 all positive powers coincide regardless of primary cost.
        for cost in (costs[:1] if z < 2 else costs):
            for t in range(1 if z < 2 else prime):
                exponents = isolate_weights(cost, prime, t)
                values = _powers(field, z, exponents)
                weights = [[1 ^ v, v] for v in values] + [[1]]
                forms = [combine(c, w, n) for c, w in zip(clauses, weights)]
                if evaluate(n, forms, field)[0]:
                    return recover(n, clauses, weights, field)
    return "NO_HIT", None
