"""Deterministic witness constructions for normalized one-extra-clause SAT.

Row i permits x_i=0 or an even parity on one of its listed masks.
"""
from collections import deque

from affine_shortfall import extract_core, representatives, satisfies
from parity_sat import indices, insert, lift, parity, reduce_row
from rainbow_probe import dependency_components, is_model, scc_basis
from reciprocal_affine import hull_basis


def selector_matrix(options):
    """Expand a multichoice core to one directed matrix, returning its projection."""
    n = len(options)
    groups, flat = [], []
    for i, group in enumerate(options):
        masks = tuple(group) or (1 << i,)
        if any(a < 0 or a.bit_length() > n for a in masks):
            raise ValueError("invalid option mask")
        groups.append(((1 << len(masks)) - 1) << len(flat))
        flat.extend(masks)
    return [sum(groups[i] for i in indices(a)) for a in flat], groups


def project(selectors, groups):
    return sum(parity(selectors & group) << i for i, group in enumerate(groups))


def _paths(adj, roots):
    paths = {v: 1 << v for v in indices(roots)}
    queue = deque(paths)
    while queue:
        v = queue.popleft()
        for w in indices(adj[v]):
            if w not in paths:
                paths[w] = paths[v] | (1 << w)
                queue.append(w)
    return paths


def choice_path_probe(options, probe):
    """Return an odd model or the unique potentially invariant reachable labels.

    Output is (point or None, reachable vertex mask, candidate label groups).
    Bit j in group i is the required diagonal of option j. Unreachable groups
    return zero. Agreement with the candidate is inconclusive.
    """
    n = len(options)
    if probe < 0 or probe.bit_length() > n:
        raise ValueError("invalid probe")
    options = [tuple(group) for group in options]
    adjacency = []
    for group in options:
        adjacent = 0
        for row in group:
            if row < 0 or row.bit_length() > n:
                raise ValueError("invalid option mask")
            adjacent |= row
        adjacency.append(adjacent)
    paths = _paths(adjacency, probe)
    reachable = sum(1 << i for i in paths)
    candidate = [0] * n
    witness = None
    for i, path in paths.items():
        ancestors = path ^ (1 << i)
        for j, row in enumerate(options[i]):
            expected = 1 ^ parity(row & ancestors)
            candidate[i] |= expected << j
            if witness is None and expected != ((row >> i) & 1):
                witness = path
    if witness is not None and (not parity(probe & witness) or not is_model(options, witness)):
        raise ArithmeticError("shortest-path witness failed verification")
    return witness, reachable, candidate


def path_probe(rows, probe):
    """Single-matrix specialization returning (point or None, reach, diagonal)."""
    witness, reachable, groups = choice_path_probe([(row,) for row in rows], probe)
    return witness, reachable, sum(group << i for i, group in enumerate(groups))


def choice_uniform_probe_family(options):
    """Find a probe with an odd model for every simultaneous option labeling.

    Return (probe, at most n+1 supports), or None precisely when each probe
    has some invariant labeling. Diagonal entries in the input are ignored.
    """
    n = len(options)
    options = [tuple(group) for group in options]
    off = [0] * n
    for i, group in enumerate(options):
        for a in group:
            if a < 0 or a.bit_length() > n:
                raise ValueError("invalid option mask")
            off[i] |= a & ~(1 << i)
    incoming = [0] * n
    for i, row in enumerate(off):
        for j in indices(row):
            incoming[j] |= 1 << i
    single_arc_vertices = 0
    for u in range(n):
        for row in options[u]:
            present = incoming[u] & row
            absent = incoming[u] & ~row
            if present and absent:
                v = present & -present
                w = absent & -absent
                return v | w, [v, w, (1 << u) | v, (1 << u) | w]
        if not (incoming[u] & off[u]):
            single_arc_vertices |= 1 << u

    oriented = [a & single_arc_vertices for a in off]
    shortest = None
    for i in indices(single_arc_vertices):
        paths = _paths(oriented, 1 << i)
        for j in indices(incoming[i] & single_arc_vertices):
            if j in paths and (shortest is None or paths[j].bit_count() < shortest.bit_count()):
                shortest = paths[j]
    if shortest is None:
        return None
    probe = shortest
    supports = [shortest]
    if shortest.bit_count() % 2 == 0:
        omitted = shortest & -shortest
        u = omitted.bit_length() - 1
        # A shortest cycle in this oriented subgraph is induced.
        predecessor = incoming[u] & shortest
        probe ^= omitted
        supports.append(predecessor | omitted)
    supports.extend(1 << i for i in indices(probe))
    return probe, supports


def uniform_probe_family(rows):
    """Single-matrix specialization of choice_uniform_probe_family."""
    return choice_uniform_probe_family([(row,) for row in rows])


def component_basis(rows):
    """Actual basis for SCCs with reciprocal internal dependencies, or None."""
    if any(a < 0 or a.bit_length() > len(rows) for a in rows):
        raise ValueError("invalid matrix")
    for block in dependency_components(rows):
        if any(((rows[i] >> j) ^ (rows[j] >> i)) & 1 for i in block for j in block):
            return None
    points, _ = scc_basis([(a,) for a in rows], lambda local: hull_basis([a for a, in local]))
    return points


def oracle_basis(options, odd_exists):
    """Build a basis of actual models relative to an exact odd-probe decision oracle.

    odd_exists(options, probe) is called on the same dimension; an empty group
    pins that coordinate to zero. Polynomial oracle overhead excludes oracle time.
    """
    options = [tuple(c) for c in options]
    n = len(options)
    if any(a < 0 or a.bit_length() > n for c in options for a in c):
        raise ValueError("invalid option mask")
    pivots, basis = {}, []
    while True:
        # Reducing the coordinate units computes a projection modulo the span.
        residues = [reduce_row(1 << i, 0, pivots)[0] for i in range(n)]
        for j in range(n):
            probe = sum(((v >> j) & 1) << i for i, v in enumerate(residues))
            if probe and odd_exists(options, probe):
                break
        else:
            return basis
        restricted = options.copy()
        x = 0
        for i, group in enumerate(options):
            restricted[i] = ()
            if not odd_exists(restricted, probe):
                restricted[i] = group
                x |= 1 << i
        if not is_model(options, x) or not parity(probe & x) or not insert(x, 0, pivots)[0]:
            raise ArithmeticError("oracle answers did not yield an independent odd model")
        basis.append(x)


def _simplify(group, unit):
    # The row is tested only on x_i=1. Opposite parities there cover every
    # point, while the unit mask itself can never be even.
    masks = set(group) - {unit}
    if 0 in masks or any(a ^ unit in masks for a in masks):
        return (0,)
    return tuple(sorted(masks))


def _local_reciprocal(options):
    rows = []
    for i, group in enumerate(options):
        masks = _simplify(group, 1 << i)
        if len(masks) > 1:
            return None
        rows.append(masks[0] if masks else 1 << i)
    if any(((row >> j) ^ (rows[j] >> i)) & 1 for i, row in enumerate(rows) for j in range(i)):
        return None
    return hull_basis(rows)


def horn_basis(options):
    """Basis of actual least models for recognized Horn rows, or None.

    On the active slice every surviving option must be a single signed
    literal in another variable, with at most one positive literal per row.
    """
    options = [tuple(group) for group in options]
    n = len(options)
    if any(a < 0 or a.bit_length() > n for group in options for a in group):
        raise ValueError("invalid option mask")
    rules = []
    for i, group in enumerate(options):
        unit = 1 << i
        masks = _simplify(group, unit)
        if masks == (0,):
            continue
        premise, head = unit, 0
        for a in masks:
            variable = a & ~unit
            if variable.bit_count() != 1:
                return None
            if a & unit:
                if head:
                    return None
                head = variable
            else:
                premise |= variable
        rules.append((premise, head))
    def least_model(x):
        while True:
            old = x
            for premise, head in rules:
                if (x & premise) == premise:
                    if not head:
                        return None
                    x |= head
            if x == old:
                return x

    distinct = set()
    for i in range(n):
        point = least_model(1 << i)
        if point is not None:
            distinct.add(point)
    # Equal least models are exactly the mutually implying live coordinates.
    # One least model per class gives a unitriangular family.
    return sorted(distinct)


def _fixed_basis(options):
    points = horn_basis(options)
    return _local_reciprocal(options) if points is None else points


def geodesic_probe(options, probe):
    """Find an odd model given by a prefix of any shortest path from the probe.

    Retains at most two parity states per vertex for each endpoint option.
    Returns None when this path family supplies no witness.
    """
    options = [tuple(group) for group in options]
    n = len(options)
    if probe < 0 or probe.bit_length() > n:
        raise ValueError("invalid probe")
    arcs = []
    for group in options:
        neighbors = 0
        for a in group:
            if a < 0 or a.bit_length() > n:
                raise ValueError("invalid option mask")
            neighbors |= a
        arcs.append(neighbors)
    order = list(indices(probe))
    depth = {v: 0 for v in order}
    parents = [[] for _ in options]
    for u in order:
        for v in indices(arcs[u]):
            if v not in depth:
                depth[v] = depth[u] + 1
                order.append(v)
            if depth[v] == depth[u] + 1:
                parents[v].append(u)

    targets = {}
    for target in order:
        for test in options[target]:
            targets.setdefault(test, set()).add(target)
    for test, endpoints in targets.items():
        # Store one representative shortest path per attainable parity
        # of this endpoint option, shared by all rows using the same mask.
        states = {}
        for v in order:
            bit = 1 << v
            current = [None, None]
            value = (test >> v) & 1
            if parents[v]:
                for u in parents[v]:
                    for old, path in enumerate(states[u]):
                        if path is not None and current[old ^ value] is None:
                            current[old ^ value] = path | bit
            else:
                current[value] = bit
            states[v] = current
            witness_path = current[0]
            if v not in endpoints or witness_path is None:
                continue
            prefix = 0
            for u in order:
                if witness_path >> u & 1:
                    prefix |= 1 << u
                    if any(not parity(a & prefix) for a in options[u]):
                        if not is_model(options, prefix) or not parity(probe & prefix):
                            raise ArithmeticError("invalid geodesic-prefix witness")
                        return prefix
            raise ArithmeticError("even endpoint lost during path extraction")
    return None


def probe_model(options, probes):
    """Return a genuine normalized model odd on some probe, or None if absent.

    The general exact fallback can enumerate a full strongly connected block.
    """
    options = [tuple(group) for group in options]
    probes = sorted(set(probes))
    n = len(options)
    if any(a < 0 or a.bit_length() > n for group in options for a in group) or any(
            a < 0 or a.bit_length() > n for a in probes):
        raise ValueError("invalid option mask or probe")
    probes = [a for a in probes if a]
    if not probes:
        return None
    options = [_simplify(group, 1 << i) for i, group in enumerate(options)]
    for probe in probes:
        point, _, _ = choice_path_probe(options, probe)
        if point is not None:
            return point
    for probe in probes:
        point = geodesic_probe(options, probe)
        if point is not None:
            return point
    basis, _ = scc_basis(options, _fixed_basis)
    return next((x for x in basis if any(parity(a & x) for a in probes)), None)


def solve(n, clauses):
    """Decide signed affine clauses of transversal shortfall zero or one.

    A pair (a,b) tests a.x=b over GF(2). Returns (SAT, assignment),
    (UNSAT, None), or (OUTSIDE_PROMISE, None) for shortfall above one.
    """
    clauses = [tuple(c) for c in clauses]
    if n < 0 or any(a < 0 or a.bit_length() > n or b not in (0, 1)
                    for group in clauses for a, b in group):
        raise ValueError("invalid affine input")
    selected, reached = representatives(clauses)
    shortfall = len(clauses) - len(selected)
    if shortfall > 1:
        return "OUTSIDE_PROMISE", None
    if shortfall == 0:
        witness = lift(selected.values())
    else:
        basis, core = extract_core(clauses, selected, reached)
        matched, extra = core[:-1], core[-1]
        origin = sum(next(b for a, b in group if a == 1 << i) << i
                     for i, group in enumerate(matched))
        x = origin
        if not satisfies([extra], origin):
            # After translating by origin the distinguished option enforces
            # y_i=0. On y_i=1 we can absorb each RHS in its diagonal bit.
            options = [[a ^ ((b ^ parity(a & origin)) << i) for a, b in group]
                       for i, group in enumerate(matched)]
            y = probe_model(options, (a for a, _ in extra))
            if y is None:
                return "UNSAT", None
            x ^= y
        equations = [(a, (x >> i) & 1) for i, a in enumerate(basis)]
        equations.extend(option for i, option in selected.items() if i not in reached)
        witness = lift(equations)
    if witness is None or not satisfies(clauses, witness):
        raise ArithmeticError("lift failed to satisfy the original signed clauses")
    return "SAT", witness
