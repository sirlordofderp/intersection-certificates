"""Signed CNF by exact XOR decomposition and reversible quotient of local sums."""
from itertools import combinations, product

from norm_contraction import _coordinates
from parity_sat import indices


def groups(n, clauses):
    table = {}
    for clause in clauses:
        fixed = {}
        for j in clause:
            if not 1 <= abs(j) <= n:
                raise ValueError("invalid variable")
            i = abs(j)-1
            if i in fixed and fixed[i] != int(j < 0):
                break
            fixed[i] = int(j < 0)
        else:
            scope = sum(1 << i for i in fixed)
            table.setdefault(scope, set()).add(sum(b << i for i, b in fixed.items()))
    return tuple(sorted(table.items()))


def label(table, x):
    return sum(1 << i for i, (mask, fail) in enumerate(table) if x & mask in fail)


def components(n, table):
    """Mixed second differences for a sparse truth table. No absent-row scan."""
    parent = list(range(n))

    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i

    for scope, fail in table:
        for i, j in combinations(indices(scope), 2):
            a, b = 1 << i, 1 << j
            if root(i) != root(j) and any(
                    1 ^ ((x ^ a) in fail) ^ ((x ^ b) in fail) ^ ((x ^ a ^ b) in fail)
                    for x in fail):
                parent[root(i)] = root(j)
    blocks = {}
    for j in range(n):
        blocks[root(j)] = blocks.get(root(j), 0) | (1 << j)
    return tuple(blocks.values())


def _eliminate(t, sets):
    # A failed necessary membership test deletes a label for this target.
    # A direction in a one- or two-factor period acts on the whole sum.
    undo, removed = [], 0
    while True:
        active = [j for j, s in enumerate(sets) if len(s) > 1]
        zero = [min(s) for s in sets]
        desired = t
        for v in zero:
            desired ^= v
        changed = False
        for j in range(len(sets)):
            coords = _coordinates([x ^ zero[i] for i in active if i != j for x in sets[i]])
            good = {x for x in sets[j] if coords(desired ^ zero[j] ^ x) is not None}
            if not good:
                return None
            if len(good) < len(sets[j]):
                removed += len(sets[j])-len(good)
                sets[j] = good
                changed = True
                break
        if changed:
            continue
        step = None
        for k in (1, 2):
            for ids in combinations(active, k):
                values = {}
                for choice in product(*(sorted(sets[i]) for i in ids)):
                    v = choice[0] if k == 1 else choice[0] ^ choice[1]
                    values[v] = choice
                base = min(values)
                for v in sorted(values):
                    d = base ^ v
                    if d and all(x ^ d in values for x in values):
                        step = ids, d, values
                        break
                if step is not None:
                    break
            if step is not None:
                break
        if step is None:
            return sets, t, undo, removed
        ids, d, values = step

        def project(x):
            return min(x, x ^ d)

        pre = [{project(x): x for x in sorted(s)} for s in sets]
        undo.append((t, ids, d, values, pre))
        t = project(t)
        sets = [set(row) for row in pre]


def _xor(xs):
    result = 0
    for x in xs:
        result ^= x
    return result


def sum_solver(target, sets, complete=False):
    """Return status, labels on success, and the exact fallback budget."""
    if any(not s for s in sets):
        return "UNSAT", None, dict(reason="empty")
    reduced = _eliminate(target, [set(s) for s in sets])
    if reduced is None:
        return "UNSAT", None, dict(reason="span")
    tail, t, undo, removed = reduced
    count = 1
    for s in tail:
        count *= len(s)
    stats = dict(steps=len(undo), pair_steps=sum(len(a[1]) == 2 for a in undo),
                 pruned=removed, budget=count)
    if count > 1 and not complete:
        return "OPEN", None, stats
    for pattern in product(*(sorted(s) for s in tail)):
        if _xor(pattern) != t:
            continue
        word = list(pattern)
        for previous, ids, d, values, pre in reversed(undo):
            word = [lookup[x] for lookup, x in zip(pre, word)]
            if _xor(word) != previous:
                new = values[_xor(word[i] for i in ids) ^ d]
                for i, x in zip(ids, new):
                    word[i] = x
        if _xor(word) != target or not all(x in s for x, s in zip(word, sets)):
            raise ArithmeticError("period lift failed")
        return "SAT", word, stats
    return "UNSAT", None, stats


def solve(n, clauses, complete=False):
    """Bounded entry returns OPEN on unresolved products or large blocks.

    Complete mode uses streaming exhaustive search if even local tables
    would be too large. Variables are dense 1..n.
    """
    clauses = [tuple(c) for c in clauses]
    table = groups(n, clauses)
    pieces = components(n, table)
    cap = (n+sum(1+len(c) for c in clauses)+2)**2
    info = dict(groups=len(table), widths=[m.bit_count() for m in pieces])
    if any(1 << m.bit_count() > cap for m in pieces):
        info.update(reason="width", budget=1 << n)
        if not complete:
            return "OPEN", None, info
        answer = next((x for x in range(1 << n) if not label(table, x)), None)
        status = "SAT" if answer is not None else "UNSAT"
    else:
        base = label(table, 0)
        lists = []
        for m in pieces:
            row, x = {}, m
            while True:
                row[label(table, x) ^ base] = x
                if not x:
                    break
                x = (x-1) & m
            lists.append(row)
        status, selected, stats = sum_solver(base, lists, complete)
        info.update(stats)
        answer = _xor(row[v] for row, v in zip(lists, selected)) if selected is not None else None
    if status == "SAT" and not all(any((answer >> (abs(j)-1) & 1) == (j > 0) for j in c)
                                   for c in clauses):
        raise ArithmeticError("invalid signed reconstruction")
    return status, answer, info
