"""Exact existential joins of disjunctions of sparse ternary Walsh tests."""

from fibre_projection import directions, extend, remainder, row_space
from parity_sat import parity
from ternary_transfer import add_term, product


def evaluate(row, word):
    return sum(-c if parity(s & word) else c for s, c in row.items()) % 3


def project_rows(rows, exterior, budget):
    """A nonzero test on any row suffices. None denotes a dictionary overflow."""
    masks = set()
    basis = {}
    for row in rows:
        groups = {}
        for mask, coeff in row.items():
            groups.setdefault(remainder(mask, exterior), {})[mask] = coeff
        for terms in groups.values():
            # Multiplication by a character preserves the nonzero set.
            if len(terms) == 1:
                return [{0: 1}]
            first = min(terms)
            shifted = {s ^ first: c for s, c in terms.items()}
            masks.update(shifted)
            if len(masks) > budget:
                return None
            while shifted:
                pivot = max(shifted)
                c = shifted[pivot]
                if pivot not in basis:
                    if len(shifted) == 1:
                        return [{0: 1}]
                    basis[pivot] = {s: (a*c) % 3 for s, a in shifted.items()}
                    break
                for s, a in basis[pivot].items():
                    add_term(shifted, s, -c*a)
    return list(basis.values())


def lift_rows(rows, exterior, word):
    """Choose an extendible row and preserve every exterior parity."""
    for row in rows:
        grouped = {}
        for s, c in row.items():
            add_term(grouped, remainder(s, exterior), -c if parity(s & word) else c)
        if grouped:
            return extend(row, exterior, word)
    raise ArithmeticError("no row extends on the selected fibre")


def join(factors, budget):
    """Project a prefix after each join. Each factor is an OR of nonzero tests."""
    if budget < 1:
        raise ValueError("expected a positive dictionary budget")
    original = []
    for factor in factors:
        rows = []
        for coefficients in factor:
            row = {s: c % 3 for s, c in coefficients.items() if c % 3}
            if any(s < 0 for s in row):
                raise ValueError("negative character mask")
            if row:
                rows.append(row)
        if not rows:
            return "UNSAT", None
        original.append(rows)
    suffix = [{} for _ in original]
    exterior = {}
    for i in reversed(range(len(original))):
        suffix[i] = exterior
        masks = [s for row in original[i] for s in directions(row)]
        exterior = row_space([*exterior.values(), *masks])

    history = []
    message = [{0: 1}]
    for factor, exterior in zip(original, suffix):
        # Only two adjacent polynomial-size representations are multiplied.
        rows = [product(a, b) for a in message for b in factor]
        message = project_rows(rows, exterior, budget)
        if message is None:
            return "OUTSIDE", None
        if not message:
            return "UNSAT", None
        history.append((rows, exterior))
    word = 0
    for rows, exterior in reversed(history):
        word = lift_rows(rows, exterior, word)
    if not all(any(evaluate(row, word) for row in factor) for factor in original):
        raise ArithmeticError("join lift failed a source factor")
    return "SAT", word


def solve_signed(clauses):
    """Use two-term rows per literal, including for unbounded source width."""
    clauses = [tuple(c) for c in clauses]
    names = sorted({abs(t) for c in clauses for t in c})
    if names and names[0] == 0:
        raise ValueError("literal zero")
    bits = {v: 1 << i for i, v in enumerate(names)}
    factors = [[{0: 1, bits[abs(t)]: 2 if t > 0 else 1} for t in c] for c in clauses]
    # Include the entire interface of a width-seven sweep even on short inputs.
    budget = max(128, 2 + len(names) + sum(len(c) for c in clauses))
    status, word = join(factors, budget)
    if word is None:
        return status, None
    model = {v: bool(word & bits[v]) for v in names}
    if not all(any(model[abs(t)] == (t > 0) for t in c) for c in clauses):
        raise ArithmeticError("invalid signed join witness")
    return status, model
