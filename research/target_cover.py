"""Compile choices for a sum of punctured binary subspaces.

Each block lists binary masks on n free bits. The offset b is one bit per
entry. A block passes iff one of its observations differs from that offset.
The main theorem uses n+2 blocks. All fields in the public interface are binary.
"""
from itertools import combinations
from math import comb

from affine_shortfall import BinaryField, representatives
from norm_contraction import _kernel, _span, _coordinates
from parity_sat import indices, lift, parity
from quadratic_witness import compose


def wedge(a, b, d):
    return sum(1 << k for k, (i, j) in enumerate(combinations(range(d), 2))
               if ((a >> i & b >> j) ^ (a >> j & b >> i)) & 1)


def _xor(values):
    out = 0
    for x in values:
        out ^= x
    return out


def _tdot(a, b, f):
    return _xor(f.mul(x, y) for x, y in zip(a, b) if x and y)


def _reduce(rows, n, f, payload=None):
    """Rank and pivot product on the first n columns, with attached vectors."""
    a = [list(v)+(list(payload[i]) if payload else []) for i, v in enumerate(rows)]
    det, r = 1, 0
    for j in range(n):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        det = f.mul(det, a[r][j])
        inv = f.inv(a[r][j])
        a[r] = [f.mul(inv, x) if x else 0 for x in a[r]]
        for i in range(r+1, len(a)):
            c = a[i][j]
            if c:
                a[i] = [x ^ (f.mul(c, y) if y else 0) for x, y in zip(a[i], a[r])]
        r += 1
    return r, det, [v[n:] for v in a[r:]]


class _Separation:
    """Produce a coordinate transversal with a prescribed nonzero exterior test."""
    def __init__(self, atlas):
        self.a = a = atlas
        self.n = n = a.n
        self.m = m = n+2
        self.f = f = BinaryField(m**3+2*m+3)
        self.units = [tuple(int(i == j) for i in range(a.N)) for j in range(a.N)]
        self.owner = [c for c, group in enumerate(a.groups) for _ in group]
        self.cache = {}
        self.pairs = list(combinations(range(a.d), 2))
        self.ref = [self.units[g[0]] for g in a.groups]
        # Put every n selected groups simultaneously in general position.
        done = []
        for chosen in combinations(range(m), n):
            if not self.independent([self.ref[i] for i in chosen]):
                reps, _ = representatives([[(a.entries[j], j) for j in a.groups[i]]
                                            for i in chosen])
                if len(reps) < n:
                    raise ValueError("some n groups have no independent representatives")
                dest = self.ref.copy()
                for k, (_, j) in reps.items():
                    dest[chosen[k]] = self.units[j]
                for t in range(1, f.size):
                    trial = [self.blend(v, w, t) for v, w in zip(self.ref, dest)]
                    if all(self.independent([trial[i] for i in ids]) for ids in [chosen]+done):
                        self.ref = trial
                        break
                else:
                    raise ArithmeticError("reference interpolation failed")
            done.append(chosen)

    def blend(self, x, y, t):
        return tuple(a ^ (self.f.mul(t, a ^ b) if a != b else 0) for a, b in zip(x, y))

    def normal(self, v):
        if v not in self.cache:
            self.cache[v] = tuple(_xor(v[i] for i in indices(mask)) for mask in self.a.rows)
        return self.cache[v]

    def independent(self, vs):
        return _reduce([self.normal(v) for v in vs], self.n, self.f)[0] == len(vs)

    def full(self, vs):
        return all(self.independent(w) for w in combinations(vs, self.n))

    def eval(self, vs):
        # (det P) wedge H on n+2 rows. Row operations leave two kernel vectors.
        rank, det, residual = _reduce([self.normal(v) for v in vs], self.n, self.f, vs)
        if rank != self.n:
            return 0
        x, y = residual
        return self.f.mul(det, _xor(self.f.mul(x[i], _tdot(self.H[i], y, self.f))
                                     for i in range(self.a.N) if x[i]))

    def adjust(self, functional):
        a = self.a
        h = [[0]*a.N for _ in range(a.N)]
        for k in indices(functional):
            i, j = (a.free[x] for x in self.pairs[k])
            h[i][j] = h[j][i] = 1
        self.H = h
        # Subtract local alternating forms. On a tuple with one repeated
        # group and n singleton groups its correction uses just that group.
        for c, group in enumerate(a.groups):
            others = [v for j, v in enumerate(self.ref) if j != c][:self.n]
            det = _reduce([self.normal(v) for v in others], self.n, self.f)[1]
            for i, j in combinations(group, 2):
                value = self.eval(others+[self.units[i], self.units[j]])
                h[i][j] ^= self.f.mul(value, self.f.inv(det))
                h[j][i] = h[i][j]

    def lower(self, vs, colors):
        single = [i for i, c in enumerate(colors) if colors.count(c) == 1]
        repeats = [i for i in range(self.m) if i not in single]
        missing = next(i for i in range(self.m) if i not in colors)
        z = self.ref[missing]
        refs = [self.ref[colors[i]] for i in single]
        fixed = [vs[i] for i in repeats]
        # For one repeat, connect the tuple to the calibrated reference.
        # For two or more, require only independence of the singleton rows.
        for t in range(1, self.f.size):
            mix = [self.blend(r, vs[i], t) for r, i in zip(refs, single)]
            if not self.eval(fixed+mix):
                continue
            if len(repeats) > 2:
                if not self.independent(mix+[z]):
                    continue
                break
            path = [mix[:k]+refs[k:] for k in range(len(single)+1)]
            if not all(self.full(s+[z]) for s in path):
                continue
            # On the reference the omitted-last coordinate is zero.
            # On the destination it is nonzero. The omitted-changed
            # coordinate agrees on both sides of each one-row transition.
            for s in path:
                cur = fixed+s+[z]
                values = [self.eval(cur[:i]+cur[i+1:]) for i in range(2, len(cur))]
                if any(values) and not all(values):
                    mix = s
                    break
            else:
                raise ArithmeticError("no transition on calibrated path")
            break
        else:
            raise ArithmeticError("interpolation failed")
        cur = fixed+mix+[z]
        tags = [colors[i] for i in repeats+single]+[missing]
        for i in range(len(fixed)):
            out = cur[:i]+cur[i+1:]
            if self.eval(out):
                return out, tags[:i]+tags[i+1:]
        raise ArithmeticError("exchange failed")

    def find(self, functional):
        self.adjust(functional)
        a = self.a
        for i, j in combinations(a.free, 2):
            ids = a.pivots+[i, j]
            vs = [self.units[k] for k in ids]
            if self.eval(vs):
                break
        else:
            raise ArithmeticError("functional was local")
        colors = [self.owner[k] for k in ids]
        while len(set(colors)) < self.m:
            vs, colors = self.lower(vs, colors)
        order = [None]*self.m
        for i, c in enumerate(colors):
            for j in a.groups[c]:
                vs[i] = self.units[j]
                if self.eval(vs):
                    order[c] = j
                    break
            else:
                raise ArithmeticError("multilinear selection failed")
        return tuple(order)

def _mul(p, q):
    out = set()
    for x in p:
        for y in q:
            out.symmetric_difference_update((x | y,))
    return out


def _linear(a, b):
    return {1 << i for i in indices(a)} | ({0} if b else set())


def missing_targets(d, polynomials, degree=2):
    """Exact list of the simultaneous zeros if one further layer closes.

    None means the rank premise failed, never a conclusion about existence.
    Polynomials are sets of squarefree monomial masks with coefficient one.
    """
    mons = [sum(1 << i for i in s) for k in range(degree+2)
            for s in combinations(range(d), k)]
    index = {x: i for i, x in enumerate(mons)}
    low = sum(1 for x in mons if x.bit_count() <= degree)
    steps = [[index[x | (1 << j)] for x in mons[:low]] for j in range(d)]
    rows = []
    for p in polynomials:
        if any(x not in index or index[x] >= low for x in p):
            raise ValueError("monomial outside degree limit")
        rows.append(sum(1 << index[x] for x in p))
        for step in steps:
            rows.append(_xor(1 << step[index[x]] for x in p))
    space = _kernel(len(mons), rows)
    if len(_span(v & ((1 << low)-1) for v in space)) < len(space):
        return None
    states = [(0, space)] if space else []
    for j, step in enumerate(steps):
        new = []
        for target, basis in states:
            for bit in (0, 1):
                equations = (sum((((v >> nxt) ^ (bit*(v >> i))) & 1) << k
                                 for k, v in enumerate(basis))
                             for i, nxt in enumerate(step))
                sub = [compose(x, basis) for x in _kernel(len(basis), equations)]
                if sub:
                    new.append((target | (bit << j), sub))
        states = new
    return sorted(t for t, _ in states)


class TargetCover:
    """n+2 blocks with an independent transversal on every n of them."""
    def __init__(self, blocks):
        self.n = n = len(blocks)-2
        self.entries = [x for group in blocks for x in group]
        self.N = N = len(self.entries)
        if n < 1 or any(not b for b in blocks) or any(not 0 <= x < 1 << n for x in self.entries):
            raise ValueError("invalid blocks")
        self.groups = []
        start = 0
        for b in blocks:
            self.groups.append(list(range(start, start+len(b))))
            start += len(b)
        self.rows = [sum((x >> i & 1) << j for j, x in enumerate(self.entries))
                     for i in range(n)]
        self.pivots = sorted(x.bit_length()-1 for x in _span(self.rows))
        if len(self.pivots) != n:
            raise ValueError("deficient overall rank")
        self.free = [i for i in range(N) if i not in self.pivots]
        self.d = d = len(self.free)
        self.K = _kernel(N, self.rows)
        self.D = [sum((v >> i & 1) << j for j, v in enumerate(self.K)) for i in range(N)]
        self.local = _span(wedge(self.D[i], self.D[j], d)
                           for g in self.groups for i, j in combinations(g, 2))
        self.systems = []
        self.polynomials = []
        self.leading = []
        self.sep = _Separation(self)
        self.compile()

    def target(self, offset):
        if not 0 <= offset < 1 << self.N:
            raise ValueError("invalid offset")
        return compose(offset, self.D)

    def offset(self, target):
        if not 0 <= target < 1 << self.d:
            raise ValueError("invalid target")
        return sum(1 << self.free[i] for i in indices(target))

    def _candidate(self, selected):
        """Exactly one observation per group, in group order."""
        n, m = self.n, len(self.groups)
        relations = _kernel(m, [sum((self.entries[j] >> i & 1) << k
                                     for k, j in enumerate(selected)) for i in range(n)])
        if len(relations) != 2:
            raise ArithmeticError("selected system lacks full rank")
        test = []
        for w in relations:
            vector = sum(1 << selected[i] for i in indices(w))
            a = sum((vector >> j & 1) << i for i, j in enumerate(self.free))
            test.append((a, parity(w)))
        x, y = test
        return wedge(x[0], y[0], self.d), _mul(_linear(x[0], 1 ^ x[1]),
                                                 _linear(y[0], 1 ^ y[1]))

    def compile(self):
        d = self.d
        contains = _coordinates(self.local)
        while len(self.leading) + len(self.local) < comb(d, 2):
            obstruction = next(x for x in _kernel(comb(d, 2), self.leading) if contains(x) is None)
            selected = self.sep.find(obstruction)
            top, poly = self._candidate(selected)
            if not parity(top & obstruction) or any(parity(top & v) for v in self.local):
                raise ArithmeticError("separator failed")
            self.systems.append(selected)
            self.leading.append(top)
            self.polynomials.append(poly)
        self.exceptions = missing_targets(d, self.polynomials)

    def recover(self, offset):
        """Return an original satisfying word, or None for a missed query."""
        t = self.target(offset)
        for chosen, p in zip(self.systems, self.polynomials):
            if sum((s & t) == s for s in p) % 2:
                word = lift([(self.entries[j], 1 ^ (offset >> j & 1)) for j in chosen])
                if word is None or not self.valid(word, offset):
                    raise ArithmeticError("false positive in target cover")
                return word
        return None

    def valid(self, x, offset):
        return all(any(parity(x & self.entries[j]) != (offset >> j & 1) for j in g)
                   for g in self.groups)
