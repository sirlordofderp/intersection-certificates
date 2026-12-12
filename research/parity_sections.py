"""Parity-constrained affine sections and a two-determinant compiler for signed CNF."""

from affine_elimination import flat
from norm_contraction import _axes, _coordinates, _kernel, _span
from paired_section import _directions
from parity_sat import indices, insert, lift, parity
from principal_parity import common_basis, pencil_choice, pencil_hull, _toggle
from quadratic_witness import compose


def prescribed_section(F, probe, bit):
    """Try to construct a whole paired right inverse inside a prescribed hyperplane.

    Return None when this section class fails. This does not refute a fixed target.
    """
    if probe < 0 or probe.bit_length() > F.n or bit not in (0, 1):
        raise ValueError("invalid parity")
    if F.n != 2*F.m or not F.m:
        return None
    info = _directions(F.m, _axes(F.n), [F.polar_rows(e) for e in _axes(F.n)])
    if info is None:
        return None
    qs = info[0]
    groups, primary = [], []
    for q in qs:
        k = q.bit_length()-1
        normals = [probe]
        for i in range(F.n):
            block = F.polar_rows(1 << i)
            normals.extend(row ^ (block[k] if q >> j & 1 else 0)
                           for j, row in enumerate(block))
        basis = _kernel(F.n, normals)
        if not 1 <= len(basis) <= 2:
            return None
        choices = []
        for mask in range(1, 1 << len(basis)):
            v = compose(mask, basis)
            form = F.polar_rows(v)[k]
            if not form:
                return None
            choices.append((v, form))
        groups.append(choices)
        primary.append(choices[0][1])
    if len(_span(primary)) != F.m:
        return None
    labels = _coordinates(primary)(probe)
    if labels is None or any(len(g) > 1 and labels >> i & 1 for i, g in enumerate(groups)):
        return None

    candidates, colors, columns, weight = [], [], [], 0
    for i, choices in enumerate(groups):
        for v, form in choices:
            for d in (0, 1):
                if d and labels >> i & 1:
                    weight |= 1 << len(columns)
                columns.append(F.value(v) ^ F.constant ^ (qs[i] if d else 0))
                colors.append(1 << i)
                candidates.append((v, form, d))
    chosen = common_basis(colors, columns, weight, bit)
    if chosen is None:
        return None
    data = [candidates[i] for i in indices(chosen)]
    base = lift([(probe, bit)] + [(form, d) for _, form, d in data])
    if base is None:
        return None
    directions = [v for v, _, _ in data]
    if any(parity(row & w) for v in directions for row in F.polar_rows(v) for w in directions):
        return None
    y = F.value(base)
    images = [F.value(base ^ v) ^ y for v in directions]
    if len(_span(images)) != F.m or any(parity(probe & v) for v in directions):
        return None
    inv = _coordinates(images)
    return (base ^ compose(inv(y), directions),
            [compose(inv(e), directions) for e in _axes(F.m)])


def paired_target(F, target, probe, bit):
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    section = prescribed_section(F, probe, bit)
    if section is None:
        return "OUTSIDE", None
    origin, columns = section
    word = origin ^ compose(target, columns)
    if F.value(word) != target or parity(word & probe) != bit:
        raise ArithmeticError("invalid pinned input")
    return "SAT", word


def compile_two(clauses):
    """Two independent-column pencils on the same occurrence switches."""
    formula = [tuple(c) for c in clauses]
    if any(t == 0 for c in formula for t in c):
        raise ValueError("literal zero")
    occurrences = {}
    offsets = []
    for c in formula:
        for t in c:
            occurrences.setdefault(abs(t), []).append(len(offsets))
            offsets.append(t)
    n = len(offsets)
    equality, clauses_base = _axes(n), [0]*n
    eq_updates = [None]*n
    for group in occurrences.values():
        for j, i in enumerate(group):
            eq_updates[i] = ((1 << i) ^ (1 << group[j-1]), 1 << i)
    k = 0
    for c in formula:
        for j, t in enumerate(c):
            i = k+j
            clauses_base[i] = (1 << (k+(j+1) % len(c))) ^ ((1 << i) if t > 0 else 0)
        k += len(c)
    if any(not c for c in formula):
        clauses_base.append(0)
    return occurrences, (equality, eq_updates), (clauses_base, [(e, e) for e in _axes(n)])


def accepts(pencil, word):
    matrix, updates = pencil
    return len(_span(_toggle(matrix, updates, word))) == len(matrix)


def affine_pencil(matrix, updates, equations):
    """All simultaneous parities. Exponential in the remaining high-rank directions."""
    equations = list(equations)
    k = len(updates)
    if any(a < 0 or a.bit_length() > k or b not in (0, 1) for a, b in equations):
        raise ValueError("invalid equation")
    info = pencil_hull(matrix, updates)
    if info is None:
        return None, 0
    origin, basis = info
    residual = [(sum(parity(a & v) << j for j, v in enumerate(basis)),
                 b ^ parity(a & origin)) for a, b in equations]
    rows = flat(residual)
    if rows is None:
        return None, 0
    if not rows:
        return origin, 0
    if len(rows) == 1:
        idx = next(i for i, (a, _) in enumerate(residual) if a)
        return pencil_choice(matrix, updates, *equations[idx]), 0

    # Substitute the entire compatible affine slice. Its matrices need no
    # longer be rank-one updates. Retain the rank-one directions symbolically.
    offset = origin ^ compose(lift(rows), basis)
    start = _toggle(matrix, updates, offset)
    high, low, small = [], [], []
    for z in _kernel(len(basis), (a for a, _ in rows)):
        v = compose(z, basis)
        delta = _toggle([0]*len(matrix), updates, v)
        row = next((a for a in delta if a), 0)
        if any(a and a != row for a in delta):
            high.append(v)
        elif row:
            low.append(v)
            small.append((sum(1 << i for i, a in enumerate(delta) if a), row))
    for pattern in range(1 << len(high)):
        v = compose(pattern, high)
        free = pencil_choice(_toggle(start, updates, v), small)
        if free is not None:
            return offset ^ v ^ compose(free, low), len(high)
    return None, len(high)


def count_slice(clauses, equations):
    """Decide a low-total-mass slice of occurrence space. Bits are occurrence values.

    The proof uses one overlapping pair at equality. HIGH_MASS requests the
    general determinant routine. No branch is needed within the mass promise.
    """
    rows = flat(equations)
    if rows is None:
        return "UNSAT", None
    n = sum(map(len, clauses))
    bad = []
    j = 0
    for c in clauses:
        bad.append(tuple((1 << (j+i), int(t < 0)) for i, t in enumerate(c)))
        j += len(c)

    # Keep a basis of the current slice and add only the few rows of
    # the failure event when measuring its conditional cardinality.
    basis = {}
    for a, bit in rows:
        insert(a, bit, basis)

    def extend(current, extra):
        trial = current.copy()
        for a, b in extra:
            if insert(a, b, trial) == (0, 1):
                return None
        return trial

    def size(current):
        return 0 if current is None else 1 << (n-len(current))

    def total(current):
        return sum(size(extend(current, b)) for b in bad)

    overlap = None
    gap = size(basis)-total(basis)
    if gap < 0:
        return "HIGH_MASS", None
    if not gap:
        for i, a in enumerate(bad):
            for b in bad[:i]:
                if extend(basis, a+b) is not None:
                    overlap = a+b
                    break
            if overlap is not None:
                break
        if overlap is None:
            return "UNSAT", None
    word = 0
    for i in range(n):
        zero = extend(basis, [(1 << i, 0)])
        if zero is None:
            word |= 1 << i
            continue
        lower = size(zero)-total(zero)
        if overlap is not None:
            lower += size(extend(zero, overlap))
        if lower > 0:
            basis = zero
        else:
            word |= 1 << i
            basis = extend(basis, [(1 << i, 1)])
    if basis is None or total(basis):
        raise ArithmeticError("affine mass reconstruction failed")
    return "SAT", word


def solve_occurrences(clauses):
    """Complete signed decision. The second return value is an original model."""
    formula = [tuple(c) for c in clauses]
    groups, eq, (base, updates) = compile_two(formula)
    ties = [((1 << g[0]) | (1 << i), 0) for g in groups.values() for i in g[1:]]
    status, word = count_slice(formula, ties)
    if status == "HIGH_MASS":
        word, _ = affine_pencil(base, updates, ties)
    if word is None:
        return "UNSAT", None
    model = {name: bool(word >> g[0] & 1) for name, g in groups.items()}
    if (not accepts(eq, word) or not accepts((base, updates), word)
            or not all(any(model[abs(t)] == (t > 0) for t in c) for c in formula)):
        raise ArithmeticError("failed signed reconstruction")
    return "SAT", model
