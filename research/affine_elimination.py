"""Exact existential projection of affine-clause SAT, with bounded intermediate flats.

A flat is the common solution set of its mask/RHS equations. A formula forbids
each of its flats. Intermediate masks stay in the original physical coordinates.
"""
from itertools import combinations

from affine_shortfall import satisfies
from parity_sat import insert, lift, parity, reduce_row


def flat(equations):
    """Canonical independent equations; None denotes an empty affine flat."""
    pivots = {}
    for mask, rhs in equations:
        if insert(mask, rhs, pivots) == (0, 1):
            return None
    reduced = {}
    for j in sorted(pivots):
        reduced[j] = reduce_row(*pivots[j], reduced)
    return tuple(reduced.values())


def normals(f):
    return tuple(mask for mask, _ in f)


def _pivots(eqs):
    return {mask.bit_length()-1: (mask, b) for mask, b in eqs}


def _contained(small, large_pivots):
    return all(reduce_row(mask, 0, large_pivots)[0] == 0 for mask in small)


def _project(f, d):
    pivot = next(((v, b) for v, b in f if parity(v & d)), None)
    if pivot is None:
        return f
    v, b = pivot
    return flat((w ^ v, c ^ b) if parity(w & d) else (w, c)
                for w, c in f if (w, c) != pivot)


def _translate(f, d):
    return tuple((v, b ^ parity(v & d)) for v, b in f)


def chain_direction(scopes):
    """Find an active direction whose touched scopes form a chain, or return None."""
    spaces = sorted(set(scopes), key=lambda s: (len(s), s))
    tables = [_pivots((v, 0) for v in s) for s in spaces]
    contains = [[_contained(s, piv) for piv in tables] for s in spaces]
    for i, smallest in enumerate(spaces):
        if not smallest:
            continue
        supers = [j for j in range(len(spaces)) if contains[i][j]]
        if any(not contains[j][k] for j, k in zip(supers, supers[1:])):
            continue
        inactive = flat((v, 0) for j, s in enumerate(spaces) if not contains[i][j] for v in s)
        table = _pivots(inactive)
        outside = next((v for v in smallest if reduce_row(v, 0, table)[0]), None)
        if outside is not None:
            return lift([*inactive, (outside, 1)])
    return None


def hidden_nest_order(scopes):
    """Recognize existence of a nested flag using only input normal spaces."""
    spaces = {flat((v, 0) for v in s) for s in scopes}
    order = []
    while any(spaces):
        d = chain_direction(normals(f) for f in spaces)
        if d is None:
            return None
        order.append(d)
        spaces = {_project(f, d) for f in spaces}
    return order


def project_bad(flats, d):
    """Union of fibers covered at both endpoints. Compute all pair images exactly."""
    active, result = [], set()
    for f in flats:
        if any(parity(v & d) for v, _ in f):
            active.append(f)
        else:
            result.add(f)
    for a, b in combinations(active, 2):
        intersection = flat((*a, *_translate(b, d)))
        if intersection is not None:
            result.add(_project(intersection, d))
    return result


def _unit_step(flats, unit):
    v, excluded = unit[0]
    d = v & -v
    good = excluded ^ 1
    result = set()
    for f in flats:
        image = flat((w ^ v, b ^ good) if w & d else (w, b) for w, b in f)
        if image is not None:
            result.add(image)
    return d, result


def _allowed(flats, x):
    return all(any(parity(v & x) != b for v, b in f) for f in flats)


def maximal_flats(flats):
    """Keep the inclusion-maximal forbidden sets. Inputs are canonical nonempty flats."""
    kept = []
    for f in sorted(flats, key=lambda item: (len(item), item)):
        table = _pivots(f)
        # A lower-codimension parent contains f iff every signed parent
        # equation is implied by f. Distinct equal-codimension flats cannot contain it.
        if any(len(parent) < len(f) and
               all(reduce_row(v, b, table) == (0, 0) for v, b in parent)
               for parent in kept):
            continue
        kept.append(f)
    return set(kept)


def _compact_projection(flats, n, budget):
    parents = maximal_flats(flats)
    for i in range(n):
        d = 1 << i
        if any(v & d for f in parents for v, _ in f):
            after = project_bad(parents, d)
            if len(after) > budget:
                after = maximal_flats(after)
            if len(after) <= budget:
                return d, after
    return None


def _guarded_residual(n, flats):
    from guarded_projection import guarded_solve
    from quadratic_witness import QuadraticMap
    one = QuadraticMap(n, 1, 1, [0]*n, {})
    return guarded_solve(n, ((f, one) for f in flats))


def solve(n, clauses, *, signed_fallback=True, max_flats=None):
    """Return status, physical witness, and elimination statistics.

    OUTSIDE means the enabled projection and representation trials were
    inconclusive. Both SAT and UNSAT are conclusive on every input.
    """
    clauses = [tuple(clause) for clause in clauses]
    if n < 0 or any(v < 0 or v.bit_length() > n or b not in (0, 1)
                    for c in clauses for v, b in c):
        raise ValueError("invalid affine clause")
    flats = {flat((v, b ^ 1) for v, b in c) for c in clauses}
    flats.discard(None)
    budget = max(1, len(flats)**2) if max_flats is None else max_flats
    if budget < len(flats) or budget < 0:
        raise ValueError("flat budget must cover the initial family")
    history = []
    x = 0
    stats = dict(unit=0, nested=0, signed=0, peak=len(flats))
    while flats:
        if () in flats:
            return "UNSAT", None, stats
        unit = next((f for f in sorted(flats) if len(f) == 1), None)
        if unit is not None:
            d, after = _unit_step(flats, unit)
            method = "unit"
        else:
            d = chain_direction(normals(f) for f in flats)
            if d is not None:
                after = project_bad(flats, d)
                if len(after) > len(flats):
                    raise ArithmeticError("nested projection grew")
                method = "nested"
            else:
                if not signed_fallback:
                    return "OUTSIDE", None, stats
                method = "signed"
                for i in range(n):
                    d = 1 << i
                    if not any(v & d for f in flats for v, _ in f):
                        continue
                    after = project_bad(flats, d)
                    if len(after) <= budget:
                        break
                else:
                    compacted = _compact_projection(flats, n, budget)
                    if compacted is None:
                        status, x, details = _guarded_residual(n, sorted(flats))
                        stats["guarded_residual"] = details
                        if status != "SAT":
                            return status, None, stats
                        break
                    d, after = compacted
                    stats["compacted"] = stats.get("compacted", 0) + 1
        history.append((flats, d))
        flats = after
        stats[method] += 1
        stats["peak"] = max(stats["peak"], len(flats))
    for before, d in reversed(history):
        if not _allowed(before, x):
            x ^= d
            if not _allowed(before, x):
                raise ArithmeticError("projection lost both lifts")
    if not satisfies(clauses, x):
        raise ArithmeticError("recovered assignment fails original clauses")
    return "SAT", x, stats
