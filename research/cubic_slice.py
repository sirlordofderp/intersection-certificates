"""Filtered Boolean polynomial calculus for target-specific affine consequences."""
from itertools import combinations

from norm_contraction import _insert, _kernel
from parity_sat import indices, lift


def cubic_slice(F, target):
    """Return (offset,basis) for all affine consequences found, or (None,[]) on contradiction."""
    return degree_slice(F, target, 3)


def degree_slice(F, target, degree):
    """Close equations under linear combination and variable multiples from degree < degree.

    Any fixed degree has polynomial bit cost. The caller selects higher degrees
    explicitly because the monomial basis can grow as a power of the dimension.
    """
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    if degree < 3:
        raise ValueError("degree must be at least three")
    n = F.n
    monomials = [0] + [1 << i for i in range(n)]
    pairs = list(combinations(range(n), 2))
    monomials.extend((1 << i) | (1 << j) for i,j in pairs)
    cutoff = len(monomials)
    for d in range(3, min(n,degree)+1):
        monomials.extend(sum(1 << i for i in group) for group in combinations(range(n), d))
        if d < degree:
            cutoff = len(monomials)
    position = {monomial:i for i,monomial in enumerate(monomials)}
    rows = [0]*F.m
    coefficients = [F.constant ^ target, *F.linear, *(F.pairs.get(p,0) for p in pairs)]
    for i, a in enumerate(coefficients):
        for j in indices(a):
            rows[j] |= 1 << i
    pivots, pending = {}, []
    def add(row):
        rem, _ = _insert(row, 0, pivots)
        if rem and rem.bit_length() <= cutoff:
            pending.append(rem)
    for row in rows:
        add(row)
    while pending and 0 not in pivots:
        terms = [monomials[i] for i in indices(pending.pop())]
        for k in range(n):
            product = 0
            for term in terms:
                product ^= 1 << position[term | (1 << k)]
            add(product)
    if 0 in pivots:
        return None, []
    affine = [(row >> 1, row & 1) for i,(row,_) in pivots.items() if i <= n]
    if not affine:
        return None
    return lift(affine), _kernel(n, (v for v,_ in affine))
