"""Find a whole affine right inverse via mixed polar minors over GF(2)."""

from itertools import combinations

from norm_contraction import _axes, _coordinates, _kernel, _parts, _span
from parity_sat import insert, lift, parity, reduce_row
from quadratic_witness import compose


def _directions(m, basis, rows):
    """rows[t] gives the m rows of h -> B(h,e_t) in the supplied basis."""
    r = len(basis)
    if not m or r < m:
        return None
    spread = {a: sum(((a >> k) & 1) << (k*r) for k in range(r))
              for block in rows for a in block}

    def equations():
        for i, j in combinations(range(r), 2):
            yield (1 << (i*r+j)) ^ (1 << (j*r+i))
        for left, right in combinations(rows, 2):
            for i, j in combinations(range(m), 2):
                yield (spread[left[i]] * right[j]) ^ (spread[left[j]] * right[i])

    # Project the symmetric kernel onto output squares, without searching its points.
    squares = {}
    for packed in _kernel(r*r, equations()):
        cols = _parts(packed, r, r)
        for block in rows:
            mat = [compose(col, cols) for col in block]
            tensor = sum(parity(row & vec) << (i*m+j) for i, row in enumerate(block)
                         for j, vec in enumerate(mat))
            diag = sum(((tensor >> (i*(m+1))) & 1) << i for i in range(m))
            rem, conflict = insert(diag, tensor, squares)
            if not rem and conflict:
                return None
    if len(squares) != m:
        return None

    # A unique matrix for each diagonal gives m operators on output vectors.
    # Their joint eigenspaces split the hidden lines.
    parts = [_axes(m)]
    for i in range(m):
        new = []
        for block in parts:
            yes, no = [], []
            for q in block:
                _, tensor = reduce_row(q, 0, squares)
                p = (tensor >> (i*m)) & ((1 << m)-1)
                yes.append(p)
                no.append(q ^ p)
            for images in (no, yes):
                sub = _span(images)
                if sub:
                    new.append(sub)
        if sum(map(len, new)) != m:
            return None
        parts = new
    if any(len(block) != 1 for block in parts):
        return None
    qs = [block[0] for block in parts]
    if len(_span(qs)) != m:
        return None

    pivots, probes = [], []
    for q in qs:
        k = q.bit_length()-1
        equations = (row ^ (block[k] if q >> i & 1 else 0)
                     for block in rows for i, row in enumerate(block))
        for h in _kernel(r, equations):
            probe = sum(parity(h & block[k]) << j for j, block in enumerate(rows))
            if probe:
                pivots.append(compose(h, basis))
                probes.append(probe)
                break
        else:
            return None
    if len(_span(probes)) != m:
        return None
    return qs, pivots, probes


def diagonal_choice(columns):
    """Toggle the diagonal to make every leading principal minor invertible."""
    selected, flips = [], []
    for i, c in enumerate(columns):
        mask = (1 << (i+1))-1
        if len(_span([w & mask for w in selected] + [c & mask])) < i+1:
            c ^= 1 << i
            flips.append(1)
        else:
            flips.append(0)
        selected.append(c)
    return flips


def paired_section(F):
    """Return origin and m columns for an affine right inverse, or None."""
    if F.m == 0:
        return 0, []
    if F.n < 2*F.m:
        return None
    axes = _axes(F.n)
    info = _directions(F.m, axes, [F.polar_rows(e) for e in axes])
    return _section(F.m, F.value, info, F.polar_rows)


def _section(m, value, info, polar):
    if info is None:
        return None
    qs, pivots, probes = info
    coordinates = _coordinates(qs)
    columns = [coordinates(value(v) ^ value(0)) for v in pivots]
    base = lift(zip(probes, diagonal_choice(columns)))
    if base is None:
        return None
    # An independent certificate check also covers systems outside the promise.
    for v in pivots:
        if any(parity(row & w) for row in polar(v) for w in pivots):
            return None
    y = value(base)
    image = [value(base ^ v) ^ y for v in pivots]
    if len(_span(image)) != m:
        return None
    inverse = _coordinates(image)
    return (base ^ compose(inverse(y), pivots),
            [compose(inverse(e), pivots) for e in _axes(m)])


def _derivative(terms, v):
    result = {}
    for mask, coeff in terms.items():
        bits = mask & v
        part = bits
        while part:
            key = mask ^ part
            result[key] = result.get(key, 0) ^ coeff
            part = (part-1) & bits
    return {k: c for k, c in result.items() if c}


def affine_directions(n, m, terms):
    """Exactly those v for which F(x+v)+F(x) is affine in x."""
    basis = _axes(n)
    top = max((s.bit_count() for s in terms), default=0)
    for d in range(top-1, 1, -1):
        rows = {}
        for i, v in enumerate(basis):
            for mask, value in _derivative(terms, v).items():
                if mask.bit_count() == d:
                    for k in range(m):
                        if value >> k & 1:
                            rows[mask, k] = rows.get((mask, k), 0) | (1 << i)
        basis = [compose(word, basis) for word in _kernel(len(basis), rows.values())]
    return basis


def polynomial_section(n, m, terms):
    """Same hidden-pair theorem for explicit squarefree ANF of fixed degree.

    Cost depends on 2**degree. Never called in the unrestricted signed ledger.
    """
    if n < 0 or m < 0 or any(s < 0 or s.bit_length() > n or c < 0 or c.bit_length() > m
                              for s, c in terms.items()):
        raise ValueError("invalid polynomial map")
    if not m:
        return 0, []
    if n < 2*m:
        return None
    basis = affine_directions(n, m, terms)

    def polar(v):
        diff = _derivative(terms, v)
        if any(s.bit_count() > 1 for s in diff):
            raise ArithmeticError("non-affine derivative on a candidate direction")
        return [sum(s for s, c in diff.items() if c >> k & 1) for k in range(m)]

    def value(x):
        out = 0
        for s, c in terms.items():
            if x & s == s:
                out ^= c
        return out

    cols = [polar(v) for v in basis]
    rows = [[sum(((col[k] >> i) & 1) << j for j, col in enumerate(cols)) for k in range(m)]
            for i in range(n)]
    info = _directions(m, basis, rows)
    return _section(m, value, info, polar)


def paired_residual(F, target):
    """Try after constant derivatives and affine equations, keeping the lift."""
    from quadratic_core import contract, restore
    G, history, _ = contract(F, target)
    if G is None or G.n < 2*G.m:
        return None
    section = paired_section(G)
    if section is None:
        return None
    word = restore(section[0], history)
    if F.value(word) != target:
        raise ArithmeticError("invalid paired lift")
    return word


def compile_pin(F, target):
    """A paired base map with a single input pin encoding the source system.

    Low F.n bits give the original word. The returned mask must have even parity.
    Every source solution has the same number of lifts.
    """
    from quadratic_witness import QuadraticMap
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    d = F.n+F.m
    root = 2*F.n
    leaves = root+d+1
    m = leaves+d
    mask = (1 << m)-1
    source = (1 << F.n)-1

    def value(word):
        x = word & mask
        z = x & source
        complement_errors = z ^ ((x >> F.n) & source) ^ source
        tests = (F.value(z) ^ target) | (complement_errors << F.m)
        children = ((x >> (root+1)) | (x >> leaves)) & ((1 << d)-1)
        return (x & (word >> m)) ^ (children << root) ^ (tests << leaves)

    return QuadraticMap.interpolate(2*m, m, value), 1 << root


def stable_pin(F, target):
    """Replace the affine pin by a single independent rank-two output."""
    from quadratic_witness import QuadraticMap
    if not F.n + F.m:
        raise ValueError("stable pin needs at least one source variable or output")
    G, root = compile_pin(F, target)
    # The spare partner of the final control is free on every pinned solution.
    partner = root << (F.n+F.m+G.m)

    def value(x):
        return G.value(x) | (int(bool(x & (root | partner))) << G.m)

    return QuadraticMap.interpolate(G.n, G.m+1, value)


def chart_word(F, target, label, output):
    """Invert the paired base on the coordinate flat indexed by label.

    At output zero the root equals one exactly for non-solutions of F=target.
    """
    n, d = F.n, F.n + F.m
    root, leaves = 2*n, 2*n+d+1
    m = leaves+d
    if any(t < 0 or t.bit_length() > k for t, k in
           [(label, n), (target, F.m), (output, m)]):
        raise ValueError("invalid chart or target")
    low = (1 << n)-1
    fixed = label | ((label ^ low) << n)
    x = fixed | (output & ((1 << root)-1))
    y = ((1 << m)-1) ^ (fixed & ~output)
    z = x & low
    errors = z ^ (x >> n) ^ low
    tests = (F.value(z) ^ target) | (errors << F.m)
    x |= ((output >> leaves) ^ tests) << leaves
    x |= output & (1 << (root+d))
    for i in reversed(range(d)):
        child = ((x >> (root+i+1)) | (x >> (leaves+i))) & 1
        x |= (((output >> (root+i)) & 1) ^ child) << (root+i)
    return x | (y << m)
