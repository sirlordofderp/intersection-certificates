"""Deterministic one-probe witnesses from strongly connected affine blocks.

Row i is a list of normalized binary masks. When x_i is 1, at least one
listed mask must have even intersection with x. Zero is always a model.
"""

from collections import deque

from parity_sat import indices, insert, parity


def dependency_components(successors):
    """Strong components, with every strict dependency preceding its user."""
    n = len(successors)
    if any(m < 0 or m.bit_length() > n for m in successors):
        raise ValueError("invalid dependency mask")
    reach = [m | (1 << i) for i, m in enumerate(successors)]
    for j in range(n):
        for i in range(n):
            if reach[i] >> j & 1:
                reach[i] |= reach[j]
    # Two vertices have identical reachable sets precisely in the same SCC.
    # A strict dependency in the condensation DAG has a smaller reachable set.
    groups = {}
    for i, mask in enumerate(reach):
        groups.setdefault(mask, []).append(i)
    return [tuple(group) for mask, group in sorted(groups.items(), key=lambda item: item[0].bit_count())]


def is_model(options, point):
    return all(any(not parity(a & point) for a in options[i]) for i in indices(point))


def two_context_points(options, toggles):
    """Unitriangular witnesses on the vertices able to reach a changed option.

    The two local systems use the same option masks; in the second, each
    option's required parity is its corresponding toggle. Yields pairs of an
    actual point and a Boolean selecting the second system.
    """
    n = len(options)
    if len(toggles) != n:
        raise ValueError("one toggle group is required per pivot")
    previous = [[] for _ in options]
    successor, chosen = {}, {}
    for v, (group, labels) in enumerate(zip(options, toggles)):
        if len(group) != len(labels):
            raise ValueError("one toggle is required per option")
        for a, label in zip(group, labels):
            if a < 0 or a.bit_length() > n or label not in (0, 1):
                raise ValueError("invalid mask or toggle")
            if label:
                successor[v] = None
                chosen[v] = a
            for u in indices(a):
                previous[u].append((v, a))
    queue = deque(successor)
    while queue:
        v = queue.popleft()
        for u, a in previous[v]:
            if u not in successor:
                successor[u] = v
                chosen[u] = a
                queue.append(u)
    for start in successor:
        point = 1 << start
        v = start
        while (u := successor[v]) is not None:
            # No forward chord can skip u on a shortest path. Choosing x_u
            # now settles the active equation at v in both contexts.
            if not parity(chosen[v] & point):
                break
            point |= 1 << u
            v = u
        second = successor[v] is None and bool(parity(chosen[v] & point))
        yield point, second


def scc_basis(options, local_basis=None):
    """Return independent genuine models spanning all models, and work counts.

    An optional local_basis(local_options) may return a spanning list of actual
    models of the local zero-origin system, or None to use block enumeration.
    The implicit zero model is available in every block and boundary context.
    The count of contexts records the fibers used to construct local witnesses.
    """
    options = [tuple(group) for group in options]
    n = len(options)
    successors = []
    for group in options:
        mask = 0
        for a in group:
            if a < 0 or a.bit_length() > n:
                raise ValueError("option is not an n-bit mask")
            mask |= a
        successors.append(mask)
    components = dependency_components(successors)
    basis = []
    contexts = enumerated = specialized = varying_blocks = 0
    for block in components:
        local_rank = len(block)
        positions = {v: j for j, v in enumerate(block)}
        internal_mask = sum(1 << v for v in block)
        internal = [[(sum(1 << positions[k] for k in indices(a & internal_mask)),
                      a & ~internal_mask) for a in options[v]] for v in block]
        local = [[a for a, _ in group] for group in internal]
        for y in basis:
            toggles = [[parity(boundary & y) for _, boundary in group] for group in internal]
            if any(any(group) for group in toggles):
                break
        else:
            # Every boundary parity vanishes on a spanning family of actual
            # downstream models. Hence all fibers coincide with this one.
            contexts += 1
            points = local_basis(local) if local_basis is not None else None
            if points is None:
                enumerated += 1 << local_rank
                points = (z for z in range(1 << local_rank) if is_model(local, z))
            else:
                specialized += 1
            pivots = {}
            for z in points:
                if z < 0 or z.bit_length() > local_rank:
                    raise ValueError("invalid local model")
                if insert(z, 0, pivots)[0]:
                    basis.append(sum(1 << block[j] for j in indices(z)))
            continue
        # The union of the option graphs is strongly connected, so every
        # local vertex reaches an option changed by this actual context.
        points = list(two_context_points(local, toggles))
        if len(points) != local_rank:
            raise ArithmeticError("incomplete varying-block basis")
        for z, second in points:
            local_part = sum(1 << block[j] for j in indices(z))
            basis.append(local_part | (y if second else 0))
        contexts += 2
        varying_blocks += 1
    if any(not is_model(options, x) for x in basis):
        raise ArithmeticError("basis contains an invalid witness")
    return basis, dict(components=len(components), max_component=max(map(len, components), default=0),
                       contexts=contexts, enumerated=enumerated, specialized=specialized,
                       varying_blocks=varying_blocks)
