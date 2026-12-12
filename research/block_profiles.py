"""Compress at most ten local bits into at most one using signed CNF residuals."""
from itertools import combinations


def block_representatives(clauses, block):
    """None means the criterion failed, () certifies a local contradiction."""
    if not 1 <= len(block) <= 10 or len(set(block)) != len(block) or min(block) <= 0:
        raise ValueError("expected one to ten distinct positive variable indices")
    bit = {v: 1 << i for i, v in enumerate(block)}
    ids = {(): 0}
    groups = {}
    for clause in clauses:
        literals = set(clause)
        if any(-t in literals for t in literals):
            continue
        pos = sum(bit[t] for t in literals if t in bit)
        neg = sum(bit[-t] for t in literals if -t in bit)
        if not (pos or neg):
            if not literals:
                return ()
            continue
        outside = tuple(sorted(t for t in literals if abs(t) not in bit))
        index = ids.setdefault(outside, len(ids))
        groups[pos, neg] = groups.get((pos, neg), 0) | (1 << index)
    profiles = {}
    for w in range(1 << len(block)):
        profile = 0
        for (pos, neg), residues in groups.items():
            if not (w & pos) and w & neg == neg:
                profile |= residues
        if not profile & 1:
            profiles.setdefault(profile, w)
    minima = sorted(p for p in profiles if not any(s != p and s & p == s for s in profiles))
    if len(minima) > 2 or len(minima) == 2 and len(block) == 1:
        return None
    return tuple(profiles[p] for p in minima)


def substitute(clauses, block, words):
    """Substitute the affine line through two representatives, or its single point."""
    if not words:
        return [()], None
    left, right = words[0], words[-1]
    different = left ^ right
    selector = None
    if different:
        j = (different & -different).bit_length() - 1
        selector = block[j]
        if left >> j & 1:
            left, right = right, left
    positions = {v: i for i, v in enumerate(block)}
    result = set()
    for clause in clauses:
        residual = set()
        for literal in clause:
            j = positions.get(abs(literal))
            if j is None:
                residual.add(literal)
                continue
            first, second = (v >> j & 1 == (literal > 0) for v in (left, right))
            if first == second:
                if first:
                    break
            else:
                residual.add(-selector if first else selector)
        else:
            if not any(-t in residual for t in residual):
                result.add(tuple(sorted(residual)))
    return sorted(result), (tuple(block), selector, left, right)


def restore(step, assignment):
    block, selector, left, right = step
    word = right if selector and assignment >> (selector-1) & 1 else left
    for j, variable in enumerate(block):
        mask = 1 << (variable-1)
        assignment = (assignment & ~mask) | (mask if word >> j & 1 else 0)
    return assignment


def find_step(clauses, bound=10):
    if not 1 <= bound <= 10:
        raise ValueError("block search bound must lie in 1..10")
    variables = sorted({abs(t) for clause in clauses for t in clause})
    for size in range(1, min(len(variables), bound) + 1):
        for block in combinations(variables, size):
            words = block_representatives(clauses, block)
            if words is not None:
                return substitute(clauses, block, words)
    return None


def solve_profiles(clauses, bound=10, *, switched=True):
    """Return a checked signed witness, a contradiction, or OUTSIDE on a stall."""
    original = [tuple(c) for c in clauses]
    if any(t == 0 for c in original for t in c):
        raise ValueError("literal zero")
    if not 1 <= bound <= 10:
        raise ValueError("block search bound must lie in 1..10")
    if switched:
        from switched_pencil import solve_switched
        state, model = solve_switched(original)
        if state != "OUTSIDE":
            return state, model
        from ternary_transfer import solve_fourier
        state, model = solve_fourier(original)
        if state != "OUTSIDE":
            return state, model
        from read_twice_network import solve_tape
        state, model = solve_tape(original)
        if state != "OUTSIDE":
            return state, model
        from fibre_projection import solve_projected
        state, model = solve_projected(original)
        if state != "OUTSIDE":
            return state, model
        from walsh_join import solve_signed
        state, model = solve_signed(original)
        if state != "OUTSIDE":
            return state, model
    names = sorted({abs(t) for c in original for t in c})
    index = {v: i+1 for i, v in enumerate(names)}
    formula = [tuple(index[abs(t)] if t > 0 else -index[-t] for t in c) for c in original]
    history = []
    while formula:
        if any(not c for c in formula):
            return "UNSAT", None
        step = find_step(formula, bound)
        if step is None:
            return "OUTSIDE", None
        formula, lifting = step
        if lifting is not None:
            history.append(lifting)
    assignment = 0
    for step in reversed(history):
        assignment = restore(step, assignment)
    recovered = {v: bool(assignment >> i & 1) for i, v in enumerate(names)}
    if not all(any(recovered[abs(t)] == (t > 0) for t in c) for c in original):
        raise ArithmeticError("invalid reconstructed witness")
    return "SAT", recovered
