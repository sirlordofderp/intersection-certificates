"""Existential projection of sparse ternary Walsh nonzero tests on Boolean bits."""
from parity_sat import parity, reduce_row
from ternary_transfer import add_term, point, product


def remainder(mask, pivots):
    for j in pivots:
        if mask >> j & 1:
            mask ^= pivots[j]
    return mask


def directions(poly):
    # A common character is everywhere nonzero and can be factored out.
    first = next(iter(poly))
    return [mask ^ first for mask in poly if mask != first]


def row_space(masks):
    rows = {}
    for mask in masks:
        while mask:
            j = mask.bit_length() - 1
            if j not in rows:
                rows[j] = mask
                break
            mask ^= rows[j]
    return {j: rows[j] for j in sorted(rows, reverse=True)}


def spectrum(values, masks):
    """Walsh transform a GF(3) truth table on independent binary parities."""
    data = list(values)
    labels = [0]
    for mask in masks:
        step = len(labels)
        for i in range(0, len(data), 2 * step):
            for j in range(i, i + step):
                a, b = data[j], data[j + step]
                data[j], data[j + step] = (a+b) % 3, (a-b) % 3
        labels.extend([s ^ mask for s in labels])
    scale = pow(2, len(masks), 3)
    return {s: c * scale % 3 for s, c in zip(labels, data) if c}


def project(poly, other, budget):
    """Return a smaller exact feasibility test, or None when this rule stalls."""
    groups = {}
    for mask, coeff in poly.items():
        groups.setdefault(remainder(mask, other), []).append((mask, coeff))
    if len(groups) < 2:
        return None
    if any(len(terms) == 1 for terms in groups.values()):
        return {0: 1}
    basis, masks, rows = {}, [], []
    for terms in groups.values():
        first = terms[0][0]
        row = []
        for mask, coeff in terms:
            diff = mask ^ first
            rem, coords = reduce_row(diff, 0, basis)
            if rem:
                basis[rem.bit_length()-1] = rem, coords ^ (1 << len(masks))
                coords = 1 << len(masks)
                masks.append(diff)
                if (1 << len(masks)) > budget:
                    return None
            row.append((coords, coeff))
        rows.append(row)
    allowed = [int(any(sum(-c if parity(mask & w) else c for mask, c in row) % 3
                       for row in rows)) for w in range(1 << len(masks))]
    return spectrum(allowed, masks)


def extend(poly, other, word):
    restricted = {}
    for mask, coeff in poly.items():
        add_term(restricted, remainder(mask, other), -coeff if parity(mask & word) else coeff)
    if not restricted:
        raise ArithmeticError("empty fibre during inverse projection")
    change = point(restricted)
    # Solve each homogeneous row for its leading pivot, in ascending order.
    for j in reversed(other):
        if parity(change & other[j]):
            change ^= 1 << j
    return word ^ change


def solve_factors(factors, budget, *, joint=True):
    """Find an assignment making all supplied Walsh sums nonzero; cap failed joins."""
    pending = []
    for coefficients in factors:
        factor = {s: c % 3 for s, c in coefficients.items() if c % 3}
        if not factor:
            return "UNSAT", None
        if len(factor) > 1:
            pending.append(factor)
    history = []
    while pending:
        supports = [directions(f) for f in pending]
        for i in reversed(range(len(pending))):
            other = row_space(mask for j, support in enumerate(supports) if j != i
                              for mask in support)
            replacement = project(pending[i], other, budget)
            if replacement is None:
                continue
            if not replacement:
                return "UNSAT", None
            history.append((pending[i], other))
            if len(replacement) == 1:
                pending.pop(i)
            else:
                pending[i] = replacement
            break
        else:
            break
    accumulated = {0: 1}
    for factor in pending:
        accumulated = product(accumulated, factor)
        if not accumulated:
            return "UNSAT", None
        if len(accumulated) > budget:
            if not joint:
                return "OUTSIDE", None
            from walsh_join import join
            status, word = join([[f] for f in pending], budget)
            if status == "OUTSIDE":
                from quadratic_core import solve_spectral
                n = max(m.bit_length() for f in pending for m in f)
                status, word, _ = solve_spectral(pending, n)
            if word is None:
                return status, None
            break
    else:
        word = point(accumulated)
    for factor, other in reversed(history):
        word = extend(factor, other, word)
    return "SAT", word


def solve_projected(clauses):
    """Build signed small-scope tests, project them, and check the source witness."""
    from switched_pencil import clause_equations
    names = sorted({abs(t) for c in clauses for t in c})
    if names and names[0] == 0:
        raise ValueError("literal zero")
    dense = {v: i+1 for i, v in enumerate(names)}
    source = [[dense[abs(t)] if t > 0 else -dense[abs(t)] for t in c] for c in clauses]
    equations = clause_equations(source, False)
    if equations is None:
        return "OUTSIDE", None
    polynomials = []
    for row in equations:
        bits = sorted({1 << j for term in row for j in range(term.bit_length()) if term >> j & 1})
        words = [0]
        for bit in bits:
            words.extend([w | bit for w in words])
        values = [1 - (sum((w & t) == t for t in row) % 2) for w in words]
        polynomials.append(spectrum(values, bits))
    status, word = solve_factors(polynomials, (2 + len(names) + len(source)) ** 2)
    if word is None:
        return status, None
    model = {v: bool(word >> i & 1) for i, v in enumerate(names)}
    if not all(any(model[abs(t)] == (t > 0) for t in c) for c in clauses):
        raise ArithmeticError("fibre witness failed original clauses")
    return status, model
