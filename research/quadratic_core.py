"""Simultaneous projection, exact counts and reverse lifting for binary quadratics."""

from check_decoder_loss import pin_first, zero_count
from fibre_projection import row_space
from parity_sat import indices, insert, lift, parity, reduce_row
from quadratic_witness import QuadraticMap, compose, kernel


def _read(mask, forms):
    return sum(parity(mask & a) << j for j, a in enumerate(forms))


def _combine(F, forms):
    """Apply an output map, keeping the input coordinates."""
    return QuadraticMap(F.n, len(forms), _read(F.constant, forms),
                        [_read(a, forms) for a in F.linear],
                        {ij: _read(c, forms) for ij, c in F.pairs.items()})


def _common_radical(F):
    def normals():
        for j in range(F.n):
            yield from F.polar_rows(1 << j)
    return kernel(F.n, normals())


def _linear_step(F, characters):
    """Impose all constant/linear row combinations, retaining independent quadratics."""
    equations = []
    for c in characters:
        mask = sum(parity(a & c) << j for j, a in enumerate(F.linear))
        equations.append((mask, parity(c & F.constant)))
    offset = lift(equations)
    if offset is None:
        return None
    basis = kernel(F.n, (mask for mask, _ in equations))
    pivots = row_space(characters)
    keep = [1 << j for j in range(F.m) if j not in pivots]
    selected = _combine(F, keep)
    reduced = QuadraticMap.interpolate(len(basis), len(keep),
                                       lambda y: selected.value(offset ^ compose(y, basis)))
    return reduced, offset, basis


def _radical_step(F, radical):
    """Eliminate all inputs acting by constant output translations at once."""
    corrections = {}
    for h in radical:
        insert(F.value(h) ^ F.constant, h, corrections)
    forms = kernel(F.m, (v for v, _ in corrections.values()))
    pivots = row_space(radical)
    free = [i for i in range(F.n) if i not in pivots]
    relabel = {v: j for j, v in enumerate(free)}
    pairs = {(relabel[i], relabel[j]): c for (i, j), c in F.pairs.items()
             if i in relabel and j in relabel}
    restricted = QuadraticMap(len(free), F.m, F.constant, [F.linear[i] for i in free], pairs)
    return _combine(restricted, forms), [1 << i for i in free], corrections


def contract(F, target):
    """Return a zero-target core, reverse records and log2 of each lift multiplicity."""
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    F = QuadraticMap(F.n, F.m, F.constant ^ target, F.linear, F.pairs)
    history = []
    exponent = 0
    while True:
        radical = _common_radical(F)
        if radical:
            reduced, basis, corrections = _radical_step(F, radical)
            exponent += len(radical) - len(corrections)
            history.append((0, basis, F, corrections))
            F = reduced
            continue
        affine = kernel(F.m, F.pairs.values())
        if not affine:
            return F, history, exponent
        step = _linear_step(F, affine)
        if step is None:
            return None, [], 0
        F, offset, basis = step
        history.append((offset, basis, None, None))


def restore(word, history):
    for offset, basis, original, corrections in reversed(history):
        word = offset ^ compose(word, basis)
        if original is not None:
            remainder, displacement = reduce_row(original.value(word), 0, corrections)
            if remainder:
                raise ArithmeticError("core word cannot be lifted")
            word ^= displacement
    return word


def _equations(F):
    rows = [set() for _ in range(F.m)]
    for j in indices(F.constant):
        rows[j].add(0)
    for i, c in enumerate(F.linear):
        for j in indices(c):
            rows[j].add(1 << i)
    for (a, b), c in F.pairs.items():
        for j in indices(c):
            rows[j].add((1 << a) | (1 << b))
    return rows


def solve_core(F, target):
    """Return a decision and exact original count on small cores, otherwise OUTSIDE."""
    core, history, exponent = contract(F, target)
    if core is None:
        return "UNSAT", None, {"count": 0}
    stats = dict(inputs=core.n, outputs=core.m, steps=len(history), free=exponent)
    budget = (F.n + F.m + 2).bit_length() - 1
    if min(core.n, core.m) > budget:
        return "OUTSIDE", None, stats
    if core.n <= core.m:
        models = [x for x in range(1 << core.n) if core.value(x) == 0]
        count = len(models)
        point = models[0] if models else None
    else:
        rows = _equations(core)
        count = zero_count(rows, core.n)
        point = 0
        if count:
            for j in range(core.n):
                zero = [pin_first(row, 0) for row in rows]
                if zero_count(zero, core.n - j - 1):
                    rows = zero
                else:
                    rows = [pin_first(row, 1) for row in rows]
                    point |= 1 << j
    stats["count"] = count << exponent
    if not count:
        return "UNSAT", None, stats
    word = restore(point, history)
    if F.value(word) != target:
        raise ArithmeticError("core recovery failed the prescribed target")
    return "SAT", word, stats


def recognize(factors, n):
    """Recover binary quadratic failure bits from ternary nonzero tests, or fail.

    Certify every derivative by coefficient comparison, even for dense masks.
    """
    from ternary_transfer import add_term, product
    from walsh_join import evaluate
    factors = list(factors)
    if n < 0 or any(m < 0 or m.bit_length() > n for f in factors for m in f):
        raise ValueError("character outside the declared domain")

    def failure(x):
        return sum((not evaluate(row, x)) << i for i, row in enumerate(factors))

    F = QuadraticMap.interpolate(n, len(factors), failure)
    for k, row in enumerate(factors):
        # 1+f² is the negative of the failure sign. Negation cancels in ratios.
        phase = product(row, row)
        add_term(phase, 0, 1)
        polar = [0]*n
        for (i, j), c in F.pairs.items():
            if c >> k & 1:
                polar[i] |= 1 << j
                polar[j] |= 1 << i
        for i, shift in enumerate(polar):
            sign = (F.linear[i] >> k) & 1
            for m, c in phase.items():
                expected = (-c if ((m >> i) & 1) ^ sign else c) % 3
                if phase.get(m ^ shift) != expected:
                    return None
    return F


def solve_spectral(factors, n):
    """A representation switch on the same scalar Walsh factors."""
    from walsh_join import evaluate
    factors = list(factors)
    F = recognize(factors, n)
    if F is None:
        return "OUTSIDE", None, {"nonquadratic": True}
    status, word, stats = solve_core(F, 0)
    if word is not None and not all(evaluate(row, word) for row in factors):
        raise ArithmeticError("switch failed a source test")
    return status, word, stats
