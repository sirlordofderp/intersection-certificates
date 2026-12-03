"""Linearized four-index Pfaffians of the polar pencil, over the binary field."""
from itertools import combinations

from norm_contraction import _axes, _center, _complement, _kernel, _pack, _span
from quadratic_witness import QuadraticMap, compose


def pfaffian_kernel(F):
    """Symmetric matrices X annihilating all linearized four-index Pfaffians."""
    m = F.m
    entries = {(i,j): F.pairs.get((i,j), 0) for i,j in combinations(range(F.n), 2)}
    # Disjoint m-bit blocks give the tensor product of two masks without carries.
    spread = {a: sum(((a >> k) & 1) << (k*m) for k in range(m)) for a in set(entries.values())}
    def equations():
        for i,j in combinations(range(m), 2):
            yield (1 << (i*m+j)) ^ (1 << (j*m+i))
        for i,j,k,l in combinations(range(F.n), 4):
            yield (spread[entries[i,j]] * entries[k,l] ^
                   spread[entries[i,k]] * entries[j,l] ^
                   spread[entries[i,l]] * entries[j,k])
    return _kernel(m*m, equations())


def pfaffian_slice(F, target):
    """Recover norm characters from the diagonal image and verify their target fiber."""
    if F.n < 4 or F.m < 2:
        return None
    words = pfaffian_kernel(F)
    characters = _span(sum(((word >> (i*(F.m+1))) & 1) << i for i in range(F.m))
                       for word in words)
    s = len(characters)
    if s < 2 or 2*s > F.n:
        return None
    Q = QuadraticMap(F.n, s, _pack(F.constant, characters),
                     [_pack(a, characters) for a in F.linear],
                     {p:_pack(a, characters) for p,a in F.pairs.items()})
    radical = _kernel(F.n, (r for e in _axes(F.n) for r in Q.polar_rows(e)))
    if len(radical) != F.n-2*s or any(Q.value(h) != Q.constant for h in radical):
        return None
    cols = _complement(F.n, radical)
    quotient = QuadraticMap.interpolate(len(cols), s, lambda z: Q.value(compose(z,cols)))
    center = _center(quotient, _pack(target, characters))
    if center is None:
        return None
    return compose(center, cols), radical
