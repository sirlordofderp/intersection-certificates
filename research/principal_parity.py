"""Binary affine hulls and actual witnesses for nonsingular principal sets."""
from collections import deque

from norm_contraction import _coordinates, _kernel, _span
from parity_sat import indices, parity, insert, reduce_row
from rainbow_probe import dependency_components


def _restrict(matrix, group):
    return [sum(((matrix[i] >> j) & 1) << k for k, j in enumerate(group)) for i in group]


def _embed(word, group):
    return sum(1 << group[i] for i in indices(word))


def _transpose(matrix, n):
    out = [0]*n
    for i, row in enumerate(matrix):
        for j in indices(row):
            out[j] |= 1 << i
    return out


def _cut(matrix, tr):
    """Both cross blocks must have rank one. Enumerate one pivot in each."""
    n = len(matrix)
    if n < 4:
        return None
    full = (1 << n)-1
    edges = [(i, j) for i, row in enumerate(matrix) for j in indices(row) if i != j]
    for a, b in edges:
        for d, c in edges:
            left, right = (1 << a) | (1 << c), (1 << b) | (1 << d)
            if left & right:
                continue
            # An incorrect entry with row u and column v rules out u in
            # the left side simultaneously with v in the right side.
            closure = []
            for u in range(n):
                fwd = matrix[u] ^ (matrix[a] if matrix[u] >> b & 1 else 0)
                rev = tr[u] ^ (tr[c] if tr[u] >> d & 1 else 0)
                closure.append(fwd | rev | (1 << u))
            for j in range(n):
                for i in range(n):
                    if closure[i] >> j & 1:
                        closure[i] |= closure[j]
            forced = closure[a] | closure[c]
            if forced & right or forced.bit_count() > n-2:
                continue
            for more in closure:
                side = forced | more
                if not side & right and 2 <= side.bit_count() <= n-2:
                    return list(indices(side)), list(indices(full ^ side)), a, b, c, d
    return None


def _marked(matrix, group, outgoing, incoming):
    k = len(group)
    sub = _restrict(matrix, group)
    return [row | (((matrix[i] >> outgoing) & 1) << k)
            for row, i in zip(sub, group)] + [
                sum(((matrix[incoming] >> v) & 1) << i for i, v in enumerate(group))]


def _glue(children):
    # The two virtual bits agree. Take the kernel of their difference.
    out, pivot = [], None
    for group, basis in children:
        k = len(group)
        for value in basis:
            x = _embed(value & ((1 << k)-1), group)
            if value >> k:
                if pivot is None:
                    pivot = x
                    continue
                x ^= pivot
            out.append(x)
    return _span(out)


def _connected(matrix):
    tr = _transpose(matrix, len(matrix))
    if tr == matrix:
        # Loops and loop-free pairs, with the loops allowed to span
        # either endpoint of an edge when both diagonals are one.
        return _span((1 << i) | (1 << j) for i, row in enumerate(matrix)
                     for j in indices(row) if i <= j)
    split = _cut(matrix, tr)
    if split is not None:
        left, right, a, b, c, d = split
        lhs = _marked(matrix, left, b, d)
        rhs = _marked(matrix, right, c, a)
        return _glue([(left, _connected(lhs)), (right, _connected(rhs))])
    # On an asymmetric cut-free block, invariant labels are exactly
    # tail potentials a_i = g_i + g_j for every arc i -> j.
    n = len(matrix)
    equations = ((1 << i) ^ (1 << (n+i)) ^ (1 << (n+j))
                 for i, row in enumerate(matrix) for j in indices(row))
    labels = [v & ((1 << n)-1) for v in _kernel(2*n, equations)]
    return _kernel(n, labels)


def principal_span(matrix):
    """Basis of the binary *span*, not necessarily actual feasible sets."""
    return [_embed(v, block) for block in dependency_components(matrix)
            for v in _connected(_restrict(matrix, block))]


def odd_principal(matrix, probe):
    """An actual nonsingular principal set with odd intersection, or None."""
    n = len(matrix)
    if probe < 0 or probe.bit_length() > n:
        raise ValueError("invalid probe")
    if not any(parity(v & probe) for v in principal_span(matrix)):
        return None
    kept = list(range(n))
    for j in range(n):
        trial = [i for i in kept if i != j]
        if any(parity(_embed(v, trial) & probe)
               for v in principal_span(_restrict(matrix, trial))):
            kept = trial
    word = sum(1 << j for j in kept)
    if not parity(word & probe) or len(_span(_restrict(matrix, kept))) != len(kept):
        raise ArithmeticError("principal witness failed")
    return word


def _apply(matrix, v):
    return sum(parity(row & v) << i for i, row in enumerate(matrix))


def _toggle(matrix, updates, mask):
    out = list(matrix)
    for j in indices(mask):
        u, v = updates[j]
        for i in indices(u):
            out[i] ^= v
    return out


def _augment(matrix, updates):
    """Return a shortest augmenting path of rank-one toggles, or zero."""
    n = len(matrix)
    pivots = {}
    for i, column in enumerate(_transpose(matrix, n)):
        insert(column, 1 << i, pivots)
    if len(pivots) == n:
        return 0
    # A generalized inverse gives a preimage on the image and kills
    # the nonpivot-coordinate complement of the image.
    data = [reduce_row(u, 0, pivots) for u, _ in updates]
    domain_kernel = _kernel(n, matrix)
    paths = {i: 1 << i for i, (_, v) in enumerate(updates)
             if any(parity(h & v) for h in domain_kernel)}
    queue = deque(paths)
    while queue:
        j = queue.popleft()
        remainder, lift = data[j]
        if remainder:
            return paths[j]
        for i, (_, v) in enumerate(updates):
            if i not in paths and parity(v & lift):
                paths[i] = paths[j] | (1 << i)
                queue.append(i)
    return 0


def pencil_choice(matrix, updates, probe=0, bit=0):
    """An invertible GF(2) rank-one switch setting of specified parity, or None.

    matrix is a list of row masks. Each (u,v) toggles the outer product u v^T.
    """
    n = len(matrix)
    if (any(m < 0 or m.bit_length() > n for m in matrix)
            or any(m < 0 or m.bit_length() > n for uv in updates for m in uv)
            or probe < 0 or probe.bit_length() > len(updates) or bit not in (0, 1)):
        raise ValueError("invalid binary pencil")
    base, chosen = list(matrix), 0
    while True:
        path = _augment(base, updates)
        if not path:
            break
        chosen ^= path
        base = _toggle(base, updates, path)
    if len(_span(base)) < n:
        return None
    if parity(chosen & probe) == bit:
        return chosen
    transfer = _transfer(base, updates)
    flip = odd_principal(transfer, probe)
    if flip is None:
        return None
    result = chosen ^ flip
    if parity(result & probe) != bit or len(_span(_toggle(matrix, updates, result))) != n:
        raise ArithmeticError("failed switch recovery")
    return result


def _transfer(base, updates):
    solve = _coordinates(_transpose(base, len(base)))
    inverse_columns = [solve(u) for u, _ in updates]
    return [(1 << i) ^ _apply(inverse_columns, v)
            for i, (_, v) in enumerate(updates)]


def pencil_hull(matrix, updates):
    """An actual invertible setting and a basis for all differences from it."""
    chosen = pencil_choice(matrix, updates)
    if chosen is None:
        return None
    base = _toggle(matrix, updates, chosen)
    return chosen, principal_span(_transfer(base, updates))


def common_basis(left, right, probe=0, bit=0):
    """A common column basis of two binary representations of specified parity."""
    if len(left) != len(right):
        raise ValueError("unequal ground sets")
    if any(x < 0 for x in left+right) or probe < 0 or probe.bit_length() > len(left) or bit not in (0, 1):
        raise ValueError("invalid representation")
    # Compress to independent rows before applying Cauchy-Binet.
    def compress(columns):
        width = max(map(int.bit_length, columns), default=0)
        return _span(_transpose(columns, width))
    L, R = compress(left), compress(right)
    r = len(L)
    if len(R) != r:
        return None
    # First find any common basis by ordinary augmentations. Equivalently
    # augment a zero pencil and retain the labels on its determinant monomial.
    n = len(left)
    a, b = _transpose(L, n), _transpose(R, n)
    updates = list(zip(a, b))
    if pencil_choice([0]*r, updates) is None:
        return None
    word = (1 << n)-1
    for i in range(n):
        trial = word ^ (1 << i)
        if pencil_choice([0]*r, [updates[j] for j in indices(trial)]) is not None:
            word = trial
    if word.bit_count() != r:
        raise ArithmeticError("failed to extract a common basis")
    if parity(word & probe) == bit:
        return word
    basis = list(indices(word))
    other = list(indices(((1 << n)-1) ^ word))
    read_l = _coordinates([a[i] for i in basis])
    read_r = _coordinates([b[i] for i in basis])
    top = _transpose([read_l(a[j]) for j in other], r)
    block = [row << r for row in top] + [read_r(b[j]) for j in other]
    ordered = basis + other
    labels = sum(((probe >> j) & 1) << i for i, j in enumerate(ordered))
    change = odd_principal(block, labels)
    if change is None:
        return None
    result = word ^ _embed(change, ordered)
    if (result.bit_count() != r or parity(result & probe) != bit
            or any(len(_span([cols[i] for i in indices(result)])) != r for cols in (a, b))):
        raise ArithmeticError("failed basis exchange")
    return result
