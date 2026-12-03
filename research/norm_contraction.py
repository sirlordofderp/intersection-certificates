"""Certified contraction of a target fiber given by a hidden anisotropic binary norm."""
from itertools import combinations

from parity_sat import indices, parity
from quadratic_witness import QuadraticMap, compose, small_masks


def _insert(row, label, pivots):
    while row:
        i = row.bit_length()-1
        if i not in pivots:
            pivots[i] = row, label
            break
        other, attached = pivots[i]
        row ^= other
        label ^= attached
    return row, label


def _span(vectors):
    pivots = {}
    for v in vectors:
        _insert(v, 0, pivots)
    return [v for v, _ in pivots.values()]


def _coordinates(columns):
    pivots = {}
    for i, v in enumerate(columns):
        _insert(v, 1 << i, pivots)

    def read(v):
        label = 0
        while v:
            pair = pivots.get(v.bit_length()-1)
            if pair is None:
                return None
            v ^= pair[0]
            label ^= pair[1]
        return label
    return read


def _kernel(n, equations):
    pivots = {}
    for row in equations:
        _insert(row, 0, pivots)
    # Resolve pivot variables as expressions in all free variables at once.
    expressions, columns = [], []
    for i in range(n):
        if i in pivots:
            row = pivots[i][0] ^ (1 << i)
            expression = compose(row, expressions)
        else:
            expression = 1 << len(columns)
            columns.append(0)
        expressions.append(expression)
        for j in indices(expression):
            columns[j] |= 1 << i
    return columns


def _parts(word, width, count):
    mask = (1 << width)-1
    return [(word >> (width*i)) & mask for i in range(count)]


def _axes(n):
    return [1 << i for i in range(n)]


def _operator_space(F, derivations=False):
    # Unknowns are the columns of A and, for derivations, of D.
    n, m = F.n, F.m
    rows = [F.polar_rows(e) for e in _axes(n)]
    def equations():
        for i, j in combinations(range(n), 2):
            value = F.pairs.get((i,j), 0)
            for k in range(m):
                equation = (rows[j][k] << (n*i)) ^ (rows[i][k] << (n*j))
                if derivations:
                    equation ^= sum(1 << (n*n + m*t + k) for t in indices(value))
                yield equation
    return _kernel(n*n + (m*m if derivations else 0), equations())


def original_space(F):
    """Span of images after normalizing self-adjoints by the lower-rank scalar shift."""
    axes = _axes(F.n)
    pivots = {}
    for word in _operator_space(F):
        a = _parts(word, F.n, F.n)
        shifted = [x ^ e for x, e in zip(a, axes)]
        if len(_span(shifted)) < len(_span(a)):
            a = shifted
        for x in a:
            _insert(x, 0, pivots)
    return [x for x, _ in pivots.values()]


def _complement(n, subspace):
    pivots = {}
    for h in subspace:
        _insert(h, 0, pivots)
    return [e for e in _axes(n) if _insert(e, 0, pivots)[0]]


def _pack(x, characters):
    return sum(parity(x & c) << i for i, c in enumerate(characters))


def _quotient(F, target, subspace):
    changes = []
    for h in subspace:
        changes.append(F.value(h) ^ F.constant)
        polars = F.polar_rows(h)
        changes.extend(sum(((r >> i) & 1) << k for k, r in enumerate(polars)) for i in range(F.n))
    chars = _kernel(F.m, changes)
    complement = _complement(F.n, subspace)
    Q = QuadraticMap.interpolate(len(complement), len(chars),
            lambda x: _pack(F.value(compose(x, complement)), chars))
    return Q, _pack(target, chars), complement


def _norm_quotients(Q, target, s):
    if Q.m == s:
        yield Q, target
        return
    if not s < Q.m <= 2*s:
        return
    # Derivation output actions on a genuine pencil are simultaneous field
    # multiplications. Trace products separate its two output summands.
    words = _span(word >> (Q.n*Q.n) for word in _operator_space(Q, derivations=True))
    if len(words) > 2*s:
        return
    actions = [_parts(word, Q.m, Q.m) for word in words]
    axes = _axes(Q.m)
    seen = set()
    for i, left in enumerate(actions):
        for right in actions[:i+1]:
            power = [compose(x, left) for x in right]
            trace = power.copy()
            for _ in range(1, s):
                power = [compose(x, power) for x in power]
                trace = [a ^ b for a, b in zip(trace, power)]
            for action in (trace, [a ^ e for a, e in zip(trace, axes)]):
                if len(_span(action)) != s or tuple(action) in seen:
                    continue
                seen.add(tuple(action))
                rows = [sum(((v >> k) & 1) << j for j, v in enumerate(action)) for k in range(Q.m)]
                chars = _span(rows)
                norm = QuadraticMap(Q.n, s, _pack(Q.constant, chars),
                                    [_pack(a, chars) for a in Q.linear],
                                    {p:_pack(a, chars) for p,a in Q.pairs.items()})
                yield norm, _pack(target, chars)


def _mod(a, p):
    while a and a.bit_length() >= p.bit_length():
        a ^= p << (a.bit_length()-p.bit_length())
    return a


def _mul(a, b, p):
    acc = 0
    while b:
        if b & 1:
            acc ^= a
        b >>= 1
        a <<= 1
    return _mod(acc, p)


def _irreducible(p, s):
    x = 2
    for i in range(1, s+1):
        x = _mul(x, x, p)
        if i <= s//2:
            a, b = p, x ^ 2
            while b:
                a, b = b, _mod(a, b)
            if a != 1:
                return False
    return x == 2


def _orbit(v, columns, s):
    out = []
    for _ in range(s):
        out.append(v)
        v = compose(v, columns)
    return out, v


def _check_chart(Q, target, s, p, left, right, output):
    # Coordinates in the proposed field bases. The cross coefficient is one
    # by the choice of output basis. All coefficients are subsequently checked.
    decode = _coordinates(output)
    base = decode(Q.constant)
    def mul(a, b):
        return _mul(a, b, p)
    def pure(cols):
        f1 = decode(Q.value(cols[0])) ^ base
        fg = decode(Q.value(cols[1])) ^ base
        divisor = mul(2,2) ^ 2
        square = _coordinates([mul(divisor, e) for e in _axes(s)])(fg ^ mul(2, f1))
        return square, f1 ^ square
    a, lin_u = pure(left)
    c, lin_v = pure(right)
    if not a:
        return None
    artin = _coordinates([mul(a, mul(e,e)) ^ e for e in _axes(s)])
    if artin(c) is not None:
        return None
    columns = left + right
    mask = (1 << s)-1
    for z in small_masks(2*s, 2):
        u, v = z & mask, z >> s
        predicted = base ^ mul(a, mul(u,u)) ^ mul(u,v) ^ mul(c, mul(v,v)) ^ mul(lin_u,u) ^ mul(lin_v,v)
        if Q.value(compose(z, columns)) != compose(predicted, output):
            return None
    center = compose(lin_v | (lin_u << s), columns)
    return center if Q.value(center) == target else None


def _center(Q, target):
    s = Q.m
    if s < 2 or Q.n != 2*s:
        return None
    axes = _axes(Q.n)
    polars = [Q.polar_rows(e) for e in axes]
    first = [p[0] for p in polars]
    if len(_span(first)) != Q.n:
        return None
    invert_form = _coordinates(first)
    for j in range(1, s):
        action = [invert_form(p[j]) for p in polars]
        left, last = _orbit(1, action, s)
        if len(_span(left)) != s:
            continue
        in_left = _coordinates(left)
        tail = in_left(last)
        if tail is None or not _irreducible((1 << s) | tail, s):
            continue
        other = next(e for e in axes if in_left(e) is None)
        right, _ = _orbit(other, action, s)
        if len(_span(left + right)) != 2*s:
            continue
        output = [_pack(x, polars[other.bit_length()-1]) for x in left]
        if len(_span(output)) != s:
            continue
        center = _check_chart(Q, target, s, (1 << s) | tail, left, right, output)
        if center is not None:
            return center
    return None


def forced_slice(F, target):
    """Return (offset, basis) containing every target witness, or None."""
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    if F.n < 4 or F.m < 2:
        return None
    output = _span([*F.linear, *F.pairs.values()])
    if len(output) < F.m:
        read = _coordinates(output)
        target = read(target ^ F.constant)
        if target is None or len(output) < 2:
            return None
        F = QuadraticMap(F.n, len(output), 0, [read(a) for a in F.linear],
                         {p:read(a) for p,a in F.pairs.items()})
    radical = _kernel(F.n, (r for e in _axes(F.n) for r in F.polar_rows(e)))
    hidden = original_space(F)
    tested = set()
    for subspace in (hidden, radical, []):
        if tuple(subspace) in tested:
            continue
        tested.add(tuple(subspace))
        n = F.n-len(subspace)
        if n < 4 or n % 2:
            continue
        Q, rhs, complement = _quotient(F, target, subspace)
        for norm, goal in _norm_quotients(Q, rhs, n//2):
            offset = _center(norm, goal)
            if offset is not None:
                return compose(offset, complement), subspace
    return None


def contract(F, target):
    """Iterate certified slices and return the exact residual with an affine lift."""
    current = F
    offset, columns = 0, _axes(F.n)
    removed = []
    while (step := forced_slice(current, target)) is not None:
        point, basis = step
        removed.append(current.n-len(basis))
        reduced = QuadraticMap.interpolate(len(basis), current.m,
                    lambda x: current.value(point ^ compose(x, basis)))
        offset ^= compose(point, columns)
        columns = [compose(b, columns) for b in basis]
        current = reduced
    return current, offset, columns, removed
