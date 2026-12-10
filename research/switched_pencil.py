"""Prescribed probes of Boolean linear systems with ordered groups of switches."""
from itertools import chain

from parity_sat import indices, insert, parity, reduce_row
from quotient_sat import components


def clause_equations(clauses, absorb):
    """Each row is the exact Boolean failure function on one small scope."""
    groups = {}
    for clause in clauses:
        literals = set(clause)
        if any(-t in literals for t in literals):
            continue
        scope = frozenset(abs(t)-1 for t in literals)
        if len(scope) > 5:
            return None
        groups.setdefault(scope, []).append(literals)
    rows = []
    for scope in groups:
        if absorb and any(scope < other for other in groups):
            continue
        order = sorted(scope)
        active = chain.from_iterable(groups[s] for s in groups if s <= scope) if absorb else groups[scope]
        patterns = []
        for clause in active:
            mask = sum(1 << order.index(abs(t)-1) for t in clause)
            bad = sum(1 << order.index(-t-1) for t in clause if t < 0)
            patterns.append((mask, bad))
        table = [int(any(w & mask == bad for mask, bad in patterns)) for w in range(1 << len(order))]
        for j in range(len(order)):
            for w in range(len(table)):
                if w & (1 << j):
                    table[w] ^= table[w ^ (1 << j)]
        row = frozenset(sum(1 << order[i] for i in indices(w)) for w,v in enumerate(table) if v)
        if row:
            rows.append(row)
    return rows


def apply_columns(cols, word):
    result = 0
    for j in indices(word):
        result ^= cols[j]
    return result


def switch_tables(updates, m, budget, guards=()):
    """Factor the normalized pencil into ordered blocks and invert each local table."""
    adj = {i: [] for i in range(len(updates))}
    rev = {i: [] for i in adj}
    for j, right in enumerate(updates):
        for i, left in enumerate(updates):
            if i != j and any(apply_columns(left, col) for col in right):
                adj[j].append(i)
                rev[i].append(j)
    local_tests = {}
    for poly in guards:
        scope = 0
        for term in poly:
            scope |= term
        if not scope:
            if 0 in poly:
                return [(0, [])]
            continue
        first, *rest = indices(scope)
        local_tests.setdefault(first, []).append(poly)
        for i in rest:
            adj[first].append(i)
            rev[i].append(first)
            adj[i].append(first)
            rev[first].append(i)
    labels = components(adj, rev)
    # Kosaraju labels SCCs in source-to-sink order (second DFS on the transpose).
    groups = {}
    for i, label in labels.items():
        groups.setdefault(label, []).append(i)
    tables = []
    for group in groups.values():
        if len(group) > budget.bit_length()-1:
            return None
        scope = sum(1 << i for i in group)
        choices = []
        tests = [test for i in group for test in local_tests.get(i, ())]
        for local in range(1 << len(group)):
            selected = [i for j,i in enumerate(group) if local >> j & 1]
            assignment = sum(1 << i for i in selected)
            if any(sum((assignment & t) == t for t in test)%2 for test in tests):
                continue
            pivots = {}
            for k in range(m):
                col = 1 << k
                for i in selected:
                    col ^= updates[i][k]
                if not insert(col, 1 << k, pivots)[0]:
                    return None
            inverse = [reduce_row(1 << k, 0, pivots)[1] for k in range(m)]
            inverse.append(1 << m)  # carry the scalar probe coordinate unchanged
            choices.append((assignment, inverse))
        tables.append((scope, choices))
    return tables


def probe_basis(tables, rhs, width, functional):
    """Return a genuine control word with odd final test, or None."""
    lanes = sorted(rhs)
    initial = sum(rhs[s] << (width*l) for l,s in enumerate(lanes))
    mask = (1 << width)-1
    basis = [(initial, 0)] if initial else []
    for scope, choices in tables:
        pivots, next_basis = {}, []
        for state, path in basis:
            for selection, inverse in choices:
                image = 0
                for l,s in enumerate(lanes):
                    if s & scope & ~selection:
                        continue
                    shift = width*l
                    value = (state >> shift) & mask
                    image |= apply_columns(inverse, value) << shift
                if insert(image, 0, pivots)[0]:
                    next_basis.append((image, path | selection))
        basis = next_basis
    for state, path in basis:
        total = 0
        for l in range(len(lanes)):
            total ^= (state >> (width*l)) & mask
        if parity(functional & total):
            return path, total
    return None


def chart(n, equations, probe, reverse=False, guards=()):
    """Solve all equations and probe=0. OUTSIDE denotes a failed recognition."""
    m = len(equations)
    if m > n:
        return "OUTSIDE", None
    columns = [sum(int(1 << j in row) << i for i,row in enumerate(equations)) for j in range(n)]
    pivots, states = {}, []
    frozen = 0
    for poly in guards:
        for term in poly:
            frozen |= term
    for j in sorted(range(n), reverse=reverse):
        if frozen >> j & 1:
            continue
        if insert(columns[j], 1 << len(states), pivots)[0]:
            states.append(j)
    if len(states) != m:
        return "OUTSIDE", None
    state_mask = sum(1 << j for j in states)
    controls = [j for j in range(n) if not (state_mask >> j & 1)]
    ci = {j:i for i,j in enumerate(controls)}
    zi = {j:i for i,j in enumerate(states)}
    rhs = {}
    changes = [{} for _ in controls]
    for i,row in enumerate(equations):
        for term in row:
            data = term & state_mask
            params = term ^ data
            if not data:
                key = sum(1 << ci[j] for j in indices(params))
                rhs[key] = rhs.get(key, 0) ^ (1 << i)
            elif data.bit_count() > 1 or params.bit_count() > 1:
                return "OUTSIDE", None
            elif params:
                cols = changes[ci[params.bit_length()-1]]
                j = zi[data.bit_length()-1]
                cols[j] = cols.get(j, 0) ^ (1 << i)
    rhs = {s: reduce_row(v, 0, pivots)[1] for s,v in rhs.items()}
    updates = [tuple(reduce_row(cols.get(j, 0), 0, pivots)[1] for j in range(m))
               for cols in changes]
    local_guards = [tuple(sum(1 << ci[j] for j in indices(t)) for t in poly) for poly in guards]
    budget = n + sum(map(len, equations)) + len(probe) + sum(map(len, guards)) + 2
    tables = switch_tables(updates, m, budget, local_guards)
    if tables is None:
        return "OUTSIDE", None
    # The extra coordinate carries 1 + the control-only part of the probe.
    output = 1 << m
    rhs[0] = rhs.get(0, 0) ^ output
    for term in probe:
        if term & state_mask:
            if term.bit_count() != 1:
                return "OUTSIDE", None
            output |= 1 << zi[term.bit_length()-1]
        else:
            s = sum(1 << ci[j] for j in indices(term))
            rhs[s] = rhs.get(s, 0) ^ (1 << m)
    answer = probe_basis(tables, {s:v for s,v in rhs.items() if v}, m+1, output)
    if answer is None:
        return "UNSAT", None
    y,z = answer
    full = sum(1 << j for i,j in enumerate(controls) if y >> i & 1)
    full |= sum(1 << j for i,j in enumerate(states) if z >> i & 1)
    return "SAT", full


def solve_switched(clauses):
    original = [tuple(c) for c in clauses]
    names = sorted({abs(t) for c in original for t in c})
    if 0 in names:
        raise ValueError("literal zero")
    index = {v:i+1 for i,v in enumerate(names)}
    dense = [tuple(index[abs(t)] if t>0 else -index[-t] for t in c) for c in original]
    for absorb in (False, True):
        rows = clause_equations(dense, absorb)
        if rows is None:
            break
        # Try long affine probes early, including target constraints written as CNF.
        priority = sorted(range(len(rows)), key=lambda i: (
            max(t.bit_count() for t in rows[i]), -len(rows[i]), i))
        affine = [r for r in rows if all(t.bit_count() <= 1 for t in r)]
        nonlinear = [r for r in rows if any(t.bit_count() > 1 for t in r)]
        attempts = [(affine, (), nonlinear)]
        attempts.extend((rows[:k]+rows[k+1:], rows[k], ()) for k in priority)
        attempts.append((rows, (), ()))
        for bulk, probe, guards in attempts:
            for reverse in (True, False):
                status, word = chart(len(names), bulk, probe, reverse, guards)
                if status == "UNSAT":
                    return status, None
                if status == "SAT":
                    model = {v:bool(word >> i & 1) for i,v in enumerate(names)}
                    if not all(any(model[abs(t)] == (t > 0) for t in c) for c in original):
                        raise ArithmeticError("switched system produced an invalid signed witness")
                    return status, model
    return "OUTSIDE", None
