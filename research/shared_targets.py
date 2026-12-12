"""Shared controls for many punctured-plane blocks."""
from affine_elimination import flat
from parity_sat import lift, parity
from quadratic_witness import compose


def _count(n, eqs):
    reduced = flat(eqs)
    return 0 if reduced is None else 1 << (n-len(reduced))


def avoid_flats(n, bad, controls=()):
    """Use a fixed forest of pair corrections and conditional cardinalities.

    A failed bound returns None. This alone has no UNSAT meaning.
    """
    cond = flat(controls)
    if cond is None:
        return None
    masks = list(dict.fromkeys(flat(row) for row in bad))
    masks = [c for c in masks if c is not None and _count(n, cond+c)]
    forest = []
    singles = sum(_count(n, cond+c) for c in masks)
    initial = _count(n, cond)-singles
    if initial <= 0:
        edges = []
        for i, first in enumerate(masks):
            for j in range(i):
                w = _count(n, cond+first+masks[j])
                if w:
                    edges.append((w, i, j))
        # Hunter's spanning-tree upper bound on the union.
        colors = list(range(len(masks)))
        for w, i, j in sorted(edges, reverse=True):
            if colors[i] != colors[j]:
                colors = [colors[i] if c == colors[j] else c for c in colors]
                forest.append(masks[i]+masks[j])
                initial += w
                if initial > 0:
                    break
    if initial <= 0:
        return None
    for i in range(n):
        zero = cond+((1 << i, 0),)
        low = (_count(n, zero)-sum(_count(n, zero+c) for c in masks)
               +sum(_count(n, zero+c) for c in forest))
        cond += ((1 << i, int(low <= 0)),)
    word = lift(cond)
    if word is None or any(all(parity(a & word) == b for a, b in c) for c in masks):
        raise ArithmeticError("failed to avoid a forbidden control slice")
    return word


def couple(n, systems, controls=()):
    """A system is (TargetCover, offset, n columns of raw offset changes).

    Returns the control word and a private assignment per system on success.
    None means the bound did not establish a simultaneous hit.
    """
    bad = []
    for cover, raw, columns in systems:
        if len(columns) != n or cover.exceptions is None:
            raise ValueError("need one change per control and a complete exception list")
        t = cover.target(raw)
        changes = [cover.target(x) for x in columns]
        rows = [sum(((v >> i) & 1) << j for j, v in enumerate(changes))
                for i in range(cover.d)]
        for e in cover.exceptions:
            bad.append(tuple((row, (t ^ e) >> i & 1) for i, row in enumerate(rows)))
    y = avoid_flats(n, bad, controls)
    if y is None:
        return None
    words = []
    for cover, raw, columns in systems:
        offset = raw ^ compose(y, columns)
        x = cover.recover(offset)
        if x is None or not cover.valid(x, offset):
            raise ArithmeticError("shared control failed an original block")
        words.append(x)
    return y, words
