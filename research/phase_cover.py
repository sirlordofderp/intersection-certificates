"""Exact residuals, quadratic consequences of packings, and phase refutations.

A normal is a mask of variables, a flat is a tuple of (normal, value).
A quadratic is a frozenset of squarefree monomial masks, including 0 for one.
Columns are (flat, quadratic) with value indicator(flat) times (-1)^quadratic.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from affine_elimination import flat
from check_decoder_loss import phase_sum, value
from norm_contraction import _coordinates, _kernel
from parity_sat import indices, parity, reduce_row
from quadratic_witness import small_masks

ZERO = frozenset()
ONE = frozenset([0])
UNIT = ((), ZERO)


def forbidden(n, cnf):
    out = []
    for clause in cnf:
        if any(not 1 <= abs(x) <= n for x in clause):
            raise ValueError("invalid variable")
        f = flat((1 << (abs(x)-1), int(x < 0)) for x in clause)
        if f is not None:
            out.append(f)
    return tuple(out)


def valid(x, flats):
    return all(any(parity(x & a) != b for a, b in f) for f in flats)


def _pivots(f):
    return {a.bit_length()-1: (a, b) for a, b in f}


def _subphase(n, reduced, form):
    # Substitute every pivot as a constant plus free coordinates.
    pivots = _pivots(reduced)
    change = {}
    out = set()
    for term in form:
        if term < 0 or term.bit_length() > n or term.bit_count() > 2:
            raise ValueError("invalid quadratic")
        product = {0}
        for j in indices(term):
            if j not in change:
                mask, bit = reduce_row(1 << j, 0, pivots)
                change[j] = [1 << k for k in indices(mask)] + ([0] if bit else [])
            nxt = set()
            for a in product:
                for b in change[j]:
                    nxt.symmetric_difference_update([a | b])
            product = nxt
        out.symmetric_difference_update(product)
    return out


@lru_cache(maxsize=8192)
def _sum(n, f, form):
    if f is None:
        return 0
    return phase_sum(_subphase(n, f, form), n-len(f))


def moment(n, rows, form=ZERO):
    return _sum(n, flat(rows), frozenset(form))


def dot(n, left, right, prefix=()):
    a, p = left
    b, q = right
    return moment(n, a+b+prefix, p ^ q)


def _system(n, columns):
    gram = [[Fraction(dot(n, a, b)) for b in columns] + [Fraction(dot(n, a, UNIT))]
            for a in columns]
    pivots = []
    for i in range(len(columns)):
        k = next((k for k in range(len(pivots), len(gram)) if gram[k][i]), None)
        if k is None:
            continue
        j = len(pivots)
        gram[j], gram[k] = gram[k], gram[j]
        row = gram[j] = [x/gram[j][i] for x in gram[j]]
        for k, other in enumerate(gram):
            if j != k and other[i]:
                gram[k] = [x-other[i]*y for x, y in zip(other, row)]
        pivots.append(i)
    return [(gram[j][-1], columns[i]) for j, i in enumerate(pivots)]


def fit(n, columns):
    """Residual, independent columns, unnormalized error, arithmetic size."""
    basis = _system(n, list(columns))
    residual = [(Fraction(1), UNIT)] + [(-c, col) for c, col in basis if c]
    error = sum(c*dot(n, col, UNIT) for c, col in residual)
    bits = max(max(abs(c.numerator).bit_length(), c.denominator.bit_length())
               for c, _ in residual)
    return residual, [col for _, col in basis], error, bits


def energy(n, residual, prefix=()):
    return sum(a*b*dot(n, u, v, prefix) for a, u in residual for b, v in residual)


def _status(n, flats, residual):
    def margin(prefix):
        return energy(n, residual, prefix)-sum(
            energy(n, residual, prefix+f) for f in flats)

    if energy(n, residual) < 1:
        return "UNSAT", None
    if margin(()) <= 0:
        return "OPEN", None
    x, prefix = 0, ()
    for j in range(n):
        bit = int(margin(prefix+((1 << j, 0),)) <= 0)
        prefix += ((1 << j, bit),)
        x |= bit << j
    if not valid(x, flats):
        raise ArithmeticError("invalid mass recovery")
    return "SAT", x


def greedy(n, flats, rounds, batch=1):
    """Exact trial rule. The caller supplies a budget, an exhausted budget is OPEN."""
    flats = tuple(flats)
    columns, log = [], []
    if batch not in (1, 2):
        raise ValueError("expected singletons or pairs")
    for step in range(rounds+1):
        r, columns, R, bits = fit(n, columns)
        status, x = _status(n, flats, r)
        log.append(dict(R=str(R), rank=len(columns), bits=bits, tested=0))
        if status != "OPEN" or step == rounds:
            return status, x, log
        candidates = set()
        for f in flats:
            for g, p in [UNIT]+columns:
                a = flat(f+g)
                if a is not None and (a, p) not in columns:
                    candidates.add((a, p))
        best, pick = R, ()
        for k in range(1, batch+1):
            for extra in combinations(sorted(candidates), k):
                score = fit(n, columns+list(extra))[2]
                log[-1]["tested"] += 1
                if score < best:
                    best, pick = score, extra
        if not pick:
            return "OPEN", None, log
        log[-1]["gain"] = str((R-best)/R)
        columns += list(pick)
    raise ValueError("negative round count")


def packing(n, flats, cells):
    """Cells are pairs (index of a forbidden flat, additional equations)."""
    answer = []
    for i, rows in cells:
        if not 0 <= i < len(flats):
            raise ValueError("unknown parent")
        if any(not 0 <= a < 1 << n or b not in (0, 1) for a, b in rows):
            raise ValueError("bad equations")
        f = flat(tuple(rows)+flats[i])
        if f is None:
            continue
        fixed = sum(a for a, b in f if a.bit_count() == 1)
        ones = sum(a for a, b in f if a.bit_count() == 1 and b)
        for g, prior, pos in answer:
            if fixed & prior & (ones ^ pos):
                continue
            if flat(f+g) is not None:
                raise ValueError("overlapping packing cells")
        answer.append((f, fixed, ones))
    return tuple(f for f, _, _ in answer)


def outside_ones(n, cells, form, prefix=()):
    """Count Q=1 on a prefix off a verified disjoint packing."""
    def hits(f):
        return (moment(n, f)-moment(n, f, form))//2
    return hits(prefix)-sum(hits(prefix+f) for f in cells)


def consequences(n, cells, features=None):
    """Basis of all quadratic equations on the uncovered points, with samples.

    cells must be verified by packing. Optional features restrict the monomials.
    """
    mons = list(small_masks(n, 2)) if features is None else list(dict.fromkeys(features))
    laws, samples, rows = [], [], []
    for _ in mons:
        remainder = _kernel(len(mons), rows)
        if not remainder:
            break
        mask = remainder[0]
        form = frozenset(mons[i] for i in indices(mask))
        if not outside_ones(n, cells, form):
            laws.append(form)
            # Keep a complement of span(form) among the remaining candidates.
            rows.append(mask & -mask)
        else:
            x, prefix = 0, ()
            for j in range(n):
                bit = int(not outside_ones(n, cells, form, prefix+((1 << j, 0),)))
                x |= bit << j
                prefix += ((1 << j, bit),)
            row = sum(1 << i for i, term in enumerate(mons) if x & term == term)
            if not parity(row & mask):
                raise ArithmeticError("invalid separating sample")
            rows.append(row)
            samples.append(x)
    return laws, samples


def synthesize(n, flats, lists, features=None):
    """Produce a contradiction from the joint span, or return None."""
    records, labels, keys = [], [], {0: 0}
    for cells in lists:
        verified = packing(n, flats, cells)
        laws, _ = consequences(n, verified, features)
        for form in laws:
            records.append((cells, form))
            labels.append(sum(1 << keys.setdefault(m, len(keys)) for m in form))
    code = _coordinates(labels)(1)
    if code is None:
        return None
    return [records[j] for j in indices(code)]


def certificate(n, flats, records):
    """Validate local implications and return the exact signed phase columns."""
    cols, prefix = [], ZERO
    for block, form in records:
        form = frozenset(form)
        cells = packing(n, flats, block)
        if outside_ones(n, cells, form):
            raise ValueError("unproved quadratic")
        for f in cells:
            cols.extend([(1, (f, prefix)), (-1, (f, prefix ^ form))])
        prefix ^= form
    if prefix != ONE:
        raise ValueError("no contradiction")
    return [(Fraction(c, 2), col) for c, col in cols]
