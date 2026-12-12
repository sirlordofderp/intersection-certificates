"""Integer lattices of principal supports and of common basis differences.

Dense row lists. Supply a prime modulus or 4 for GF(2)[t]/(t^2+t+1).
The label modulus is independent of the representation field, with 0 for Z.
"""
from collections import deque

from rainbow_probe import dependency_components


class Field:
    """Arithmetic for the test representations. Primality of p != 4 is a promise."""
    def __init__(self, p):
        if p < 2:
            raise ValueError("bad order")
        self.p = p

    def mul(self, x, y):
        if self.p == 4:
            return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[x][y]
        return (x*y) % self.p

    def inv(self, x):
        if not x:
            raise ZeroDivisionError
        if self.p == 4:
            return (0, 1, 3, 2)[x]
        return pow(x, -1, self.p)

    def sub(self, x, y):
        return x ^ y if self.p == 4 else (x-y) % self.p

    def reduce(self, rows, order):
        mat = [list(row) for row in rows]
        pivots = []
        for j in order:
            i = len(pivots)
            k = next((l for l in range(i, len(mat)) if mat[l][j]), None)
            if k is None:
                continue
            mat[i], mat[k] = mat[k], mat[i]
            scale = self.inv(mat[i][j])
            mat[i] = [self.mul(scale, x) for x in mat[i]]
            for k, row in enumerate(mat):
                if k != i and row[j]:
                    mat[k] = [self.sub(x, self.mul(row[j], y)) for x, y in zip(row, mat[i])]
            pivots.append(j)
        return mat, pivots


def _cut(a, f):
    n = len(a)
    if n < 4:
        return None
    arcs = [(i, j) for i in range(n) for j in range(n) if i != j and a[i][j]]
    for i, j in arcs:
        for k, l in arcs:
            if {i, l} & {j, k}:
                continue
            p = [f.mul(row[j], f.inv(a[i][j])) for row in a]
            r = [f.mul(row[l], f.inv(a[k][l])) for row in a]
            edges = [{v for v in range(n) if a[u][v] != f.mul(p[u], a[i][v])
                      or a[v][u] != f.mul(r[v], a[k][u])} | {u} for u in range(n)]
            for v in range(n):
                for u in range(n):
                    if v in edges[u]:
                        edges[u].update(edges[v])
            for e in edges:
                side = edges[i] | edges[l] | e
                if 2 <= len(side) <= n-2 and not {j, k} & side:
                    return ((sorted(side), p, a[k]),
                            (sorted(set(range(n))-side), r, a[i]))
    return None


def _alternating(a, f):
    """Can nonzero row multipliers make a alternating?"""
    n = len(a)
    if any(a[i][i] for i in range(n)):
        return False
    scale = [0]*n
    scale[0] = 1
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j, x in enumerate(a[i]):
            if not x:
                continue
            if not a[j][i]:
                return False
            d = f.sub(0, f.mul(f.mul(scale[i], x), f.inv(a[j][i])))
            if not scale[j]:
                scale[j] = d
                queue.append(j)
            elif scale[j] != d:
                return False
    return True


def _paths(a, start):
    pred = {start: None}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j, x in enumerate(a[i]):
            if x and j not in pred:
                pred[j] = i
                queue.append(j)
    return pred


def _trace(pred, i):
    while i is not None:
        yield i
        i = pred[i]


def _reference(child):
    """Visit the marker in a shortest simple directed cycle through it."""
    s = len(child)-1
    pred = _paths(child, s)
    path = min((list(_trace(pred, i)) for i in pred if child[i][s]), key=len)
    return [int(i in path) for i in range(s+1)]


def _walks(a):
    n = len(a)
    forward = _paths(a, 0)
    reverse = _paths(list(zip(*a)), 0)

    def counts(walk):
        v = [0]*n
        for k in walk:
            v[k] += 1
        return v

    # Each list records the tails of the arcs along the path.
    go = [list(_trace(forward, i))[1:] for i in range(n)]
    back = [list(_trace(reverse, i))[:-1] for i in range(n)]
    out = [counts(go[i]+back[i]) for i in range(n)]
    out.extend(counts(go[i]+[i]+back[j]) for i in range(n) for j in range(n) if a[i][j])
    return out


def _embed(v, group, n):
    w = [0]*n
    for j, x in zip(group, v):
        w[j] = x
    return w


def _block(a, f):
    n = len(a)
    if _alternating(a, f):
        return [[int(i == k or j == k) for k in range(n)]
                for i in range(n) for j in range(i) if a[i][j]]
    cut = _cut(a, f)
    if cut is None:
        return _walks(a)
    paired = [0]*n
    out = []
    for group, col, row in cut:
        child = [[a[i][j] for j in group]+[col[i]] for i in group]
        child.append([row[j] for j in group]+[0])
        ref = _reference(child)
        for i, j in enumerate(group):
            paired[j] = ref[i]
        for v in _block(child, f):
            free = [x-v[-1]*y for x, y in zip(v[:-1], ref[:-1])]
            out.append(_embed(free, group, n))
    return out+[paired]


def _sub(a, group):
    return [[a[i][j] for j in group] for i in group]


def integer_generators(matrix, field=2):
    """Generate exactly the Z-span, with signed, potentially non-feasible rows."""
    f = Field(field)
    n = len(matrix)
    if any(len(row) != n or any(x < 0 or x >= field for x in row) for row in matrix):
        raise ValueError("expected square matrix over the given field")
    masks = [sum(1 << j for j, x in enumerate(row) if x) for row in matrix]
    return [_embed(v, group, n) for group in dependency_components(masks)
            for v in _block(_sub(matrix, group), f)]


def _nonzero(x, modulus):
    return (x % modulus if modulus else x) != 0


def principal_nonzero(matrix, labels, modulus=0, field=2):
    """Return indices of a nonsingular principal set with nonzero sum, or None."""
    n = len(matrix)
    if len(labels) != n or modulus < 0:
        raise ValueError("invalid labels or modulus")

    def has(group):
        return any(_nonzero(sum(labels[i]*x for i, x in zip(group, v)), modulus)
                   for v in integer_generators(_sub(matrix, group), field))

    kept = list(range(n))
    if not has(kept):
        return None
    for j in range(n):
        trial = [i for i in kept if i != j]
        if has(trial):
            kept = trial
    if (len(Field(field).reduce(_sub(matrix, kept), range(len(kept)))[1]) != len(kept)
            or not _nonzero(sum(labels[i] for i in kept), modulus)):
        raise ArithmeticError("principal recovery failed")
    return kept

def _basis(left, right, n, f):
    """Unweighted matroid intersection by shortest augmenting paths."""
    ground = range(n)
    r = len(f.reduce(left, ground)[1])
    if len(f.reduce(right, ground)[1]) != r:
        return None
    chosen = set()
    while len(chosen) < r:
        order = sorted(chosen)
        moves = [[] for _ in ground]
        starts = []
        ends = []
        for side, rows in enumerate((left, right)):
            mat, pivots = f.reduce(rows, order)
            assert pivots == order
            for i in ground:
                if i in chosen:
                    continue
                if any(row[i] for row in mat[len(order):]):
                    (starts if side == 0 else ends).append(i)
                    # All incoming arcs to sources or outgoing arcs from
                    # sinks can be omitted on a shortest augmenting path.
                else:
                    for j, e in enumerate(order):
                        if mat[j][i]:
                            if side == 0:
                                moves[e].append(i)
                            else:
                                moves[i].append(e)
        pred = dict.fromkeys(starts)
        queue = deque(starts)
        while queue:
            v = queue.popleft()
            if v in ends:
                chosen.symmetric_difference_update(_trace(pred, v))
                break
            for w in moves[v]:
                if w not in pred:
                    pred[w] = v
                    queue.append(w)
        else:
            return None
    return sorted(chosen)


def _exchange(left, right, base, other, f):
    r = len(base)
    lmat, _ = f.reduce(left, base)
    rmat, _ = f.reduce(right, base)
    block = [[0]*r+[row[i] for i in other] for row in lmat[:r]]
    block += [[row[i] for row in rmat[:r]]+[0]*len(other) for i in other]
    return block


def avoiding_basis(left, right, labels, forbidden=0, modulus=0, field=2):
    """Find a common column basis whose label sum differs from one value.

    Input matrices are given as rows, as opposed to principal_parity.common_basis.
    """
    n = len(labels)
    if modulus < 0 or any(len(row) != n or any(x < 0 or x >= field for x in row)
                          for rows in (left, right) for row in rows):
        raise ValueError("invalid data")
    f = Field(field)
    base = _basis(left, right, n, f)
    if base is None or _nonzero(sum(labels[i] for i in base)-forbidden, modulus):
        return base
    other = [i for i in range(n) if i not in base]
    r = len(base)
    block = _exchange(left, right, base, other, f)
    changes = [-labels[i] for i in base]+[labels[i] for i in other]
    flips = principal_nonzero(block, changes, modulus, field)
    if flips is None:
        return None
    order = base+other
    ans = sorted(set(base) ^ {order[i] for i in flips})
    if (len(ans) != r or any(len(f.reduce(m, ans)[1]) != r for m in (left, right))
            or not _nonzero(sum(labels[i] for i in ans)-forbidden, modulus)):
        raise ArithmeticError("basis recovery failed")
    return ans


def _rational(rows, n):
    """Pivot coordinates, absolute pivot minor and rational membership."""
    from fractions import Fraction
    data = [[Fraction(x) for x in row] for row in rows]
    pivots = []
    det = Fraction(1)
    for j in range(n):
        i = len(pivots)
        k = next((s for s in range(i, len(data)) if data[s][j]), None)
        if k is None:
            continue
        data[i], data[k] = data[k], data[i]
        d = data[i][j]
        det *= d
        data[i] = [x/d for x in data[i]]
        for k, v in enumerate(data):
            if k != i and v[j]:
                data[k] = [x-v[j]*y for x, y in zip(v, data[i])]
        pivots.append(j)

    def member(v):
        return all(x == sum(v[p]*row[j] for row, p in zip(data, pivots))
                   for j, x in enumerate(v))
    if len(pivots) != len(rows) or det.denominator != 1:
        raise ArithmeticError("invalid rational basis")
    return pivots, abs(det.numerator), member


class _ProjectedLattice:
    """Full rank after projection. Keep entries bounded by a known index."""
    def __init__(self, coords, divisor):
        self.coords, self.divisor = coords, divisor
        self.rows = [[divisor*int(i == j) for j in coords] for i in coords]

    def add(self, word):
        d = self.divisor
        v = [word[j] % d for j in self.coords]
        for i, row in enumerate(self.rows):
            if not v[i]:
                continue
            a, b = row[i], v[i]
            # Extended Euclidean reduction on the pivot and the new row.
            g, r, p, u, q, w = a, b, 1, 0, 0, 1
            while r:
                t = g // r
                g, r, p, u, q, w = r, g-t*r, u, p-t*u, w, q-t*w
            row[i] = g
            v[i] = 0
            for j in range(i+1, len(row)):
                x, y = row[j], v[j]
                row[j] = (p*x+q*y) % d
                v[j] = ((a//g)*y-(b//g)*x) % d

    def contains(self, word):
        d = self.divisor
        v = [word[j] % d for j in self.coords]
        for i, row in enumerate(self.rows):
            q, rem = divmod(v[i], row[i])
            if rem:
                return False
            for j in range(i+1, len(row)):
                v[j] = (v[j]-q*row[j]) % d
        return True


def actual_generators(matrix, field=2):
    """Return genuine principal supports generating the entire integer lattice."""
    n = len(matrix)
    ground = list(range(n))
    full = integer_generators(matrix, field)
    answer = []

    def extract(member):
        if all(member(v) for v in full):
            return None
        kept = ground
        for j in ground:
            trial = [i for i in kept if i != j]
            smaller = integer_generators(_sub(matrix, trial), field)
            if any(not member(_embed(v, trial, n)) for v in smaller):
                kept = trial
        word = [int(j in kept) for j in ground]
        if member(word) or len(Field(field).reduce(_sub(matrix, kept), range(len(kept)))[1]) != len(kept):
            raise ArithmeticError("failed to extract genuine generator")
        return word

    while True:
        columns, det, member = _rational(answer, n)
        fresh = extract(member)
        if fresh is None:
            break
        answer.append(fresh)
    if det > 1:
        lattice = _ProjectedLattice(columns, det)
        for v in answer:
            lattice.add(v)
        while True:
            fresh = extract(lattice.contains)
            if fresh is None:
                break
            lattice.add(fresh)
            answer.append(fresh)
    return [[i for i, x in enumerate(row) if x] for row in answer]


def representative_bases(left, right, n, field=2):
    """Genuine common bases preserving every abelian single-value avoidance query."""
    if n < 0 or any(len(row) != n or any(x < 0 or x >= field for x in row)
                    for rows in (left, right) for row in rows):
        raise ValueError("invalid representations")
    f = Field(field)
    base = _basis(left, right, n, f)
    if base is None:
        return []
    other = [i for i in range(n) if i not in base]
    block = _exchange(left, right, base, other, f)
    order = base+other
    return [base]+[sorted(set(base) ^ {order[i] for i in change})
                   for change in actual_generators(block, field)]
