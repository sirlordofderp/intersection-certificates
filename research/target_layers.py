"""Homogeneous quotient layers for wide affine target lists over GF(2)."""
from itertools import combinations
from norm_contraction import _kernel, _span
from parity_sat import indices
from quadratic_witness import compose


def _columns(evaluations, width):
    columns = [0]*width
    for i, v in enumerate(evaluations):
        for j in indices(v):
            columns[j] |= 1 << i
    return columns


def _advance(d, previous, size, initial=None):
    """Rows are relations in V tensor R_s, generator 0 is homogenization."""
    def relations():
        # For s >= 2 all products of defining relations by a monomial
        # of positive degree are inherited after moving one variable out.
        for i, j in combinations(range(d+1), 2):
            for a, b in zip(previous[i], previous[j]):
                yield (a << (size*j)) ^ (b << (size*i))
        if initial is not None:
            for i in range(1, d+1):
                yield (1 << (size*i+i)) ^ (1 << i)
            for poly in initial:
                row = 0
                for term in poly:
                    ij = [k+1 for k in indices(term)]
                    if len(ij) > 2 or (ij and ij[-1] > d):
                        raise ValueError("not a quadratic indicator")
                    i, j = [0]*(2-len(ij))+ij
                    row ^= 1 << (size*i+j)
                yield row

    dual = _kernel((d+1)*size, relations())
    col = _columns(dual, (d+1)*size)
    return [col[i*size:(i+1)*size] for i in range(d+1)], len(dual)


def _split(last, size):
    # Each functional on the final layer gives a value on every product.
    if len(_span(last[0])) != size:
        return None
    if not size:
        return []
    states = [(0, [1 << j for j in range(size)])]
    for i, block in enumerate(last[1:]):
        out = []
        for target, basis in states:
            for bit in (0, 1):
                tests = (x ^ (h if bit else 0) for x, h in zip(block, last[0]))
                rows = (sum(((a & v).bit_count() % 2) << j for j, v in enumerate(basis))
                        for a in tests)
                sub = [compose(mask, basis) for mask in _kernel(len(basis), rows)]
                if sub:
                    out.append((target | (bit << i), sub))
        states = out
    return sorted(t for t, _ in states)


def layered_zeros(d, polynomials, width):
    """Exact common zeros when the final restriction closes.

    For a spanning cover with widest block w, closure is guaranteed by w+1.
    For unrelated polynomial systems no such guarantee is assumed.
    """
    if width < 1:
        raise ValueError("positive width required")
    layers = [1, d+1]
    current = [[1 << i] for i in range(d+1)]
    for s in range(1, width+1):
        current, dim = _advance(d, current, layers[-1], polynomials if s == 1 else None)
        layers.append(dim)
        result = _split(current, dim)
        if result is not None:
            return result, layers
    return None, layers
