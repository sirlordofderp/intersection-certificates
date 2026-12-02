"""Exact Boolean moment after solving scalar multiples of binary equations."""
from math import comb

from affine_shortfall import combine, satisfies, surplus_moment
from parity_sat import indices, insert, lift, reduce_row


def _scalar_test(row):
    """Return (scalar, mask, RHS) for the row's nonzero locus, or None."""
    values = {v for v in row if v}
    if not values:
        return 0, 0, 1
    if len(values) > 1:
        return None
    scalar, = values
    mask = sum(1 << j for j, c in enumerate(row[1:]) if c)
    return scalar, mask, int(row[0] == 0)


def _parametrize(n, pivots):
    free = [i for i in range(n) if i not in pivots]
    position = {i: j for j, i in enumerate(free)}
    coordinates = []
    for i in range(n):
        mask, rhs = reduce_row(1 << i, 0, pivots)
        coordinates.append((rhs, [position[j] for j in indices(mask)]))
    return coordinates


def _on_subspace(row, coordinates, p):
    result = [row[0]] + [0] * p
    for coeff, (constant, variables) in zip(row[1:], coordinates):
        if constant:
            result[0] ^= coeff
        for j in variables:
            result[1+j] ^= coeff
    return result


def _cube_sum(p, rows, field):
    result = 0
    for x in range(1 << p):
        term = 1
        for row in rows:
            value = row[0]
            for i in indices(x):
                value ^= row[i+1]
            term = field.mul(term, value)
        result ^= term
    return result


def evaluate(n, rows, field):
    """Return the exact value and the free dimension / residual row count.

    A contradictory or identically zero binary factor returns (0, None).
    Coordinates in a row are its constant followed by its n slopes.
    """
    if n < 0:
        raise ValueError("negative dimension")
    pivots, remaining, scale = {}, [], 1
    for row in rows:
        if len(row) != n+1 or any(c < 0 or c >= field.size for c in row):
            raise ValueError("invalid weighted affine form")
        test = _scalar_test(row)
        if test is None:
            remaining.append(row)
            continue
        coeff, mask, rhs = test
        if not coeff or insert(mask, rhs, pivots) == (0, 1):
            return 0, None
        scale = field.mul(scale, coeff)
    p, h = n-len(pivots), len(remaining)
    if h < p:
        return 0, (p, h)
    coordinates = _parametrize(n, pivots)
    local = [_on_subspace(row, coordinates, p) for row in remaining]
    excess = h-p
    if (1 << p) <= comb(h, excess) * (p+1)**excess:
        value = _cube_sum(p, local, field)
    else:
        value = surplus_moment(local, p, field)
    return field.mul(scale, value), (p, h)


def recover(n, clauses, weights, field):
    """Recover an original assignment from a numeric hit; zero gives NO_HIT."""
    clauses = [tuple(clause) for clause in clauses]
    weights = [tuple(group) for group in weights]
    if (n < 0 or len(clauses) != len(weights)
            or any(len(c) != len(w) for c, w in zip(clauses, weights))
            or any(mask < 0 or mask.bit_length() > n or rhs not in (0, 1)
                   for clause in clauses for mask, rhs in clause)
            or any(w < 0 or w >= field.size for group in weights for w in group)):
        raise ValueError("invalid weighted clause input")
    rows = [combine(c, w, n) for c, w in zip(clauses, weights)]
    value, size = evaluate(n, rows, field)
    if not value:
        return "NO_HIT", None
    p, h = size
    for i, clause in enumerate(clauses):
        if _scalar_test(rows[i]) is not None:
            continue
        for literal, weight in zip(clause, weights[i]):
            if not weight:
                continue
            rows[i] = combine([literal], [1], n)
            value, after = evaluate(n, rows, field)
            if value:
                p_new, h_new = after
                if h_new != h-1 or p_new not in (p, p-1):
                    raise ArithmeticError("invalid recovery parameter transition")
                p, h = p_new, h_new
                break
        else:
            raise ArithmeticError("nonzero moment lost in witness recovery")
    if (p, h) != (0, 0):
        raise ArithmeticError("final linear system does not isolate one point")
    witness = lift([_scalar_test(row)[1:] for row in rows])
    if witness is None or not satisfies(clauses, witness):
        raise ArithmeticError("assignment fails original clauses")
    return "SAT", witness
