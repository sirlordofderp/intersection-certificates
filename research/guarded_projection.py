"""Exact private-direction elimination for guarded binary quadratic equations.

A row (guard, q) excludes precisely the points in the affine guard with q(x)=1.
Directions, guards, and reconstruction remain in physical coordinates.
"""
from collections import defaultdict
from itertools import combinations, product
from math import prod

from affine_elimination import flat
from parity_sat import indices, insert, lift, parity, reduce_row
from quadratic_witness import QuadraticMap, compose, kernel
from quotient_sat import components


def _in_guard(guard, x):
    return all(parity(v & x) == b for v, b in guard)


def _row_data(n, guard, q):
    """Return stabilizer normals and the degree on the guard, or None for an empty bad set."""
    if guard is None:
        return None
    masks = [v for v, _ in guard]
    base = lift(guard)
    directions = kernel(n, masks)
    polars = [q.polar_rows(h)[0] for h in directions]
    radical = kernel(n, masks + polars)
    constant_changes = [(h, q.value(base ^ h) ^ q.value(base)) for h in radical]
    form = lift(constant_changes)  # The derivative at base is linear on the radical.
    space = flat((v, 0) for v in [*masks, *polars, form])
    normals = tuple(v for v, _ in space)
    if len(normals) == len(masks):
        return (normals, 0) if q.value(base) else None
    degree = 2 if len(radical) < len(directions) else 1
    return normals, degree


def _prepare(n, rows):
    out = []
    for guard, q in rows:
        data = _row_data(n, guard, q)
        if data is not None:
            out.append((guard, q, *data))
    return out


def _private_step(n, rows):
    for i, (_, _, own, _) in enumerate(rows):
        rest = (v for j, (_, _, ns, _) in enumerate(rows) if i != j for v in ns)
        for d in kernel(n, rest):
            if any(parity(v & d) for v in own):
                return i, d
    return None


def _project_row(guard, q, d):
    # Either the guard can be disabled, or both points are in it together.
    if any(parity(v & d) for v, _ in guard):
        return None
    slope = q.polar_rows(d)[0]
    rhs = q.value(d) ^ q.constant
    new_guard = flat((*guard, (slope, rhs)))  # derivative is zero
    return None if new_guard is None else (new_guard, q)


def _switch(n, rows):
    """Row-reduce violation functions, grouping higher-degree rows by common guard."""
    groups = {}
    for guard, q, _, degree in rows:
        if guard and len(guard) + degree <= 2:
            source = q
            q = QuadraticMap.interpolate(n, 1, lambda x: int(_in_guard(guard, x)) * source.value(x))
            guard = ()
        groups.setdefault(guard, []).append(q)
    pairs = list(combinations(range(n), 2))
    result = []
    for guard, polys in groups.items():
        pivots = {}
        for q in polys:
            row = q.constant | sum(b << (1+i) for i, b in enumerate(q.linear))
            row |= sum(q.pairs.get(pair, 0) << (1+n+j) for j, pair in enumerate(pairs))
            row, _ = reduce_row(row, 0, pivots)
            if row:
                pivots[row.bit_length()-1] = row, 0
        # Reduced echelon form exposes cancellations independently of input order.
        reduced = {}
        for j in sorted(pivots):
            word, _ = reduce_row(*pivots[j], reduced)
            reduced[j] = word, 0
            q = QuadraticMap(n, 1, word & 1, [(word >> (1+i)) & 1 for i in range(n)],
                             {pair: 1 for k, pair in enumerate(pairs) if word >> (1+n+k) & 1})
            result.append((guard, q))
    return _prepare(n, result)


def guarded_solve(n, rows):
    """Decide when private elimination terminates, preserving a lift at each step."""
    original = []
    for guard, q in rows:
        if q.n != n or q.m != 1:
            raise ValueError("expected one scalar quadratic on the declared coordinates")
        if guard is not None:
            guard = tuple(guard)
            if any(v < 0 or v.bit_length() > n or b not in (0, 1) for v, b in guard):
                raise ValueError("invalid affine guard")
            guard = flat(guard)
        original.append((guard, q))
    live = _prepare(n, original)
    history = []
    switches = 0
    while live:
        if any(not ns for _, _, ns, _ in live):
            return "UNSAT", None, dict(steps=len(history), switches=switches)
        step = _private_step(n, live)
        if step is None:
            live = _switch(n, live)
            switches += 1
            if not live:
                break
            if any(not ns for _, _, ns, _ in live):
                return "UNSAT", None, dict(steps=len(history), switches=switches)
            step = _private_step(n, live)
            if step is None:
                return "OUTSIDE", None, dict(steps=len(history), switches=switches)
        i, d = step
        guard, q, _, _ = live.pop(i)
        history.append((guard, q, d))
        projected = _project_row(guard, q, d)
        if projected is not None:
            live.extend(_prepare(n, [projected]))
    x = 0
    for guard, q, d in reversed(history):
        if _in_guard(guard, x) and q.value(x):
            x ^= d
    if any(g is not None and _in_guard(g, x) and q.value(x) for g, q in original):
        raise ArithmeticError("guarded lift failed")
    return "SAT", x, dict(steps=len(history), switches=switches)


def map_rows(F, target):
    for j in range(F.m):
        yield (), QuadraticMap(F.n, 1, ((F.constant ^ target) >> j) & 1,
                               [(a >> j) & 1 for a in F.linear],
                               {p: 1 for p, a in F.pairs.items() if a >> j & 1})


def _quotient(a, line):
    return a ^ line if line and a & (1 << (line.bit_length()-1)) else a


def _interface(F, target, terms, line):
    """Finest physical partition with independent local output spans modulo line."""
    adj = {i: [] for i in range(F.n)}
    pivots, selected = {}, []
    for support, coefficient in terms:
        a = _quotient(coefficient, line)
        if not a:
            continue
        root = support[0]
        adj[root].extend(support[1:])
        for i in support[1:]:
            adj[i].append(root)
        rem, used = reduce_row(a, 0, pivots)
        if rem:
            pivots[rem.bit_length()-1] = rem, used ^ (1 << len(selected))
            selected.append((root, a))
        else:
            # The new column and the used original basis columns form a circuit.
            for j in indices(used):
                i = selected[j][0]
                adj[root].append(i)
                adj[i].append(root)
    rem, needed = reduce_row(_quotient(target ^ F.constant, line), 0, pivots)
    if rem:
        return None
    label = components(adj, adj)
    groups, rhs = defaultdict(list), defaultdict(int)
    for i in range(F.n):
        groups[label[i]].append(i)
    for j in indices(needed):
        root, a = selected[j]
        rhs[label[root]] ^= a
    return [(group, rhs[key]) for key, group in groups.items()]


def product_probe(F, target):
    """Recover independent local targets modulo one possibly hidden output line."""
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    terms = [((i,), a) for i, a in enumerate(F.linear) if a] + list(F.pairs.items())
    lines = sorted({0, *(1 << j for j in range(F.m)), *(a for _, a in terms)})
    budget = (F.n + F.m + 2)**3
    best = None
    for line in lines:
        groups = _interface(F, target, terms, line)
        if groups is None:
            return "UNSAT", None, dict(line=line)
        cost = sum(1 << len(group) for group, _ in groups)
        if cost <= budget and (best is None or cost < best[0]):
            best = cost, line, groups
    if best is None:
        return "OUTSIDE", None, {}
    cost, line, groups = best
    stats = dict(line=line, local_trials_bound=cost, block_sizes=[len(g) for g, _ in groups])
    fibers, base = [], 0
    for group, rhs in groups:
        columns = [1 << i for i in group]
        points = []
        for word in range(1 << len(group)):
            x = compose(word, columns)
            if _quotient(F.value(x) ^ F.constant, line) == rhs:
                points.append(x)
        if not points:
            return "UNSAT", None, stats
        base |= points[0]
        fibers.append(points)
    if F.value(base) == target:
        return "SAT", base, stats
    generators = []
    for points in fibers:
        basis, moves = {}, []
        for x in points[1:]:
            move = x ^ points[0]
            if F.value(base ^ move) == target:
                return "SAT", base ^ move, stats
            independent, _ = insert(move, 0, basis)
            if independent:
                moves.append(move)  # Keep an actual model difference, prior to row reduction.
        generators.append(moves)
    for left, right in combinations(generators, 2):
        for u in left:
            for v in right:
                x = base ^ u ^ v
                if F.value(x) == target:
                    return "SAT", x, stats
    return "UNSAT", None, stats


def _scopes(F):
    scopes = [0] * F.m
    for i, coefficient in enumerate(F.linear):
        for j in indices(coefficient):
            scopes[j] |= 1 << i
    for (i, k), coefficient in F.pairs.items():
        for j in indices(coefficient):
            scopes[j] |= (1 << i) | (1 << k)
    return scopes


def _chart_fibers(F, target, scopes, threshold, budget):
    adj = {i: [] for i in range(F.n)}
    local_rows = [j for j, scope in enumerate(scopes) if 0 < scope.bit_count() <= threshold]
    for j in local_rows:
        root, *others = indices(scopes[j])
        adj[root].extend(others)
        for i in others:
            adj[i].append(root)
    labels = components(adj, adj)
    groups = defaultdict(list)
    for i in range(F.n):
        groups[labels[i]].append(i)
    if sum(1 << len(group) for group in groups.values()) > budget:
        return None
    fibers = []
    for group in groups.values():
        columns = [1 << i for i in group]
        mask = sum(columns)
        tests = sum(1 << j for j in local_rows if scopes[j] & mask)
        points = []
        for word in range(1 << len(group)):
            x = compose(word, columns)
            if not ((F.value(x) ^ target) & tests):
                points.append(x)
        if not points:
            return []
        fibers.append(points)
    return fibers


def _joint_indicator(F, target, fibers, budget):
    """Anchored one-hot monomials in the actual local model sets, over GF(2)."""
    base = sum(f[0] for f in fibers)
    value = F.value(base)
    if value == target:
        return "SAT", base, 1
    singles = slots = 0
    for points in fibers:
        fresh = len(points)-1
        slots += fresh * (1 + singles)
        singles += fresh
    if slots + 1 > budget:
        return "OUTSIDE", None, 0
    # A monomial is a set of non-base local choices, at most one per block.
    moves, incompatible, offsets = [], [], []
    for points in fibers:
        start = len(moves)
        offsets.extend([start] * (len(points)-1))
        moves.extend(x ^ points[0] for x in points[1:])
        group_mask = ((1 << len(moves))-1) ^ ((1 << start)-1)
        incompatible.extend(group_mask ^ (1 << i) for i in range(start, len(moves)))
    factors = [[] for _ in range(F.m)]
    def add_coefficient(outputs, monomial, conflicts):
        for j in indices(outputs):
            factors[j].append((monomial, conflicts))
    add_coefficient((value ^ target) ^ ((1 << F.m)-1), 0, 0)
    single = [F.value(base ^ d) ^ value for d in moves]
    for i, a in enumerate(single):
        add_coefficient(a, 1 << i, incompatible[i])
        for j in range(offsets[i]):
            cross = F.value(base ^ moves[i] ^ moves[j]) ^ value ^ a ^ single[j]
            add_coefficient(cross, (1 << i) | (1 << j), incompatible[i] | incompatible[j])
    terms, peak = {0}, 1
    for factor in sorted(factors, key=len):
        if factor == [(0, 0)]:
            continue
        if len(factor) > budget or len(terms) * len(factor) > budget * (F.m + 1):
            return "OUTSIDE", None, peak
        after = set()
        for term in terms:
            for other, conflicts in factor:
                if term & conflicts:
                    continue
                joined = term | other
                if joined in after:
                    after.remove(joined)
                else:
                    after.add(joined)
        if not after:
            return "UNSAT", None, peak
        peak = max(peak, len(after))
        if len(after) > budget:
            return "OUTSIDE", None, peak
        terms = after
    # At a smallest surviving term, every proper submonomial has zero coefficient.
    witness = base ^ compose(min(terms, key=lambda s: (s.bit_count(), s)), moves)
    if F.value(witness) != target:
        raise ArithmeticError("anchored indicator failed original quadratic target")
    return "SAT", witness, peak


def _span_chart(F, target, groups, budget):
    """Use every row-linear consequence supported inside each proposed block."""
    if sum(1 << len(g) for g in groups) > budget:
        return "OUTSIDE", None, {}
    terms = [(1 << i, a) for i, a in enumerate(F.linear) if a]
    terms.extend(((1 << i) | (1 << j), a) for (i, j), a in F.pairs.items())
    fibers = []
    for group in groups:
        mask = sum(1 << i for i in group)
        outside = {}
        for support, a in terms:
            if support & ~mask:
                insert(a, 0, outside)
        # Evaluate the reduced local coefficient table. Reduction modulo a
        # fixed linear span is linear, so each coefficient is reduced once.
        values = [reduce_row(F.constant ^ target, 0, outside)[0]]
        physical = [0]
        for k, i in enumerate(group):
            derivatives = [reduce_row(F.linear[i], 0, outside)[0]]
            for j in group[:k]:
                pair = (min(i, j), max(i, j))
                change = reduce_row(F.pairs.get(pair, 0), 0, outside)[0]
                derivatives += [d ^ change for d in derivatives]
            values += [v ^ d for v, d in zip(values, derivatives)]
            physical += [v | (1 << i) for v in physical]
        points = [x for x, value in zip(physical, values) if not value]
        if not points:
            return "UNSAT", None, {}
        fibers.append(points)
    counts = list(map(len, fibers))
    if prod(counts) <= budget:
        stats = dict(local_models=counts, combinations_bound=prod(counts))
        for parts in product(*fibers):
            x = sum(parts)
            if F.value(x) == target:
                return "SAT", x, stats
        return "UNSAT", None, stats
    status, x, peak = _joint_indicator(F, target, fibers, budget)
    return status, x, dict(local_models=counts, peak_terms=peak)


def _dual_chart(n, selected):
    """Group essential dual spaces into independent summands and complete a basis."""
    basis, owners, dual = {}, [], []
    adj = {j: [] for j in range(len(selected))}
    for j, space in enumerate(selected):
        for normal in space:
            rem, used = reduce_row(normal, 0, basis)
            if rem:
                basis[rem.bit_length()-1] = rem, used ^ (1 << len(dual))
                dual.append(normal)
                owners.append(j)
            else:
                for k in indices(used):
                    other = owners[k]
                    adj[j].append(other)
                    adj[other].append(j)
    labels = components(adj, adj)
    groups = defaultdict(list)
    for i, j in enumerate(owners):
        groups[labels[j]].append(i)
    blocks = list(groups.values())
    for i in range(n):
        normal = 1 << i
        rem, used = reduce_row(normal, 0, basis)
        if rem:
            blocks.append([len(dual)])
            basis[rem.bit_length()-1] = rem, used ^ (1 << len(dual))
            dual.append(normal)
    return dual, blocks


def _radical_characters(F):
    size = F.n + F.m + 2
    width = min(F.n, size.bit_length())
    chars = set()
    skipped = 0
    for h in range(1, 1 << width):
        # B(h,e_i) is an output vector. A character annihilates every column
        # exactly when h belongs to the radical of its scalar polar.
        columns = [0]*F.n
        for (i, j), a in F.pairs.items():
            if h >> i & 1:
                columns[j] ^= a
            if h >> j & 1:
                columns[i] ^= a
        basis = kernel(F.m, columns)
        if (1 << len(basis)) <= size**2:
            chars.update(compose(z, basis) for z in range(1, 1 << len(basis)))
        else:
            skipped += 1
    return chars, width, skipped


def intrinsic_product(F, target, *, radicals=False):
    """Find local domains from the linear variables on which output equations depend."""
    if radicals:
        selectors, width, _ = _radical_characters(F)
    else:
        selectors = [1 << j for j in range(F.m)]
        selectors += [a ^ b for a, b in combinations(selectors, 2)]
    candidates = []
    for char in selectors:
        if radicals:
            polar = [0]*F.n
            for (i, j), a in F.pairs.items():
                if parity(char & a):
                    polar[i] |= 1 << j
                    polar[j] |= 1 << i
            pivots = {}
            for row in polar:
                insert(row, 0, pivots)
                if len(pivots) >= width:
                    break
            if len(pivots) >= width:
                continue
        q = QuadraticMap(F.n, 1, parity(char & (F.constant ^ target)),
                         [parity(char & a) for a in F.linear],
                         {p: 1 for p, a in F.pairs.items() if parity(char & a)})
        data = _row_data(F.n, (), q)
        if data is not None:
            space, _ = data
            if not space:
                return "UNSAT", None, dict(character=char)
            candidates.append((len(space), char, space))
    independent, selected = {}, []
    for rank, char, space in sorted(candidates):
        rem, _ = insert(char, 0, independent)
        if rem:
            selected.append((rank, space))
    budget = (F.n + F.m + 2)**3
    for cutoff in sorted({rank for rank, _ in selected}, reverse=True):
        dual, blocks = _dual_chart(F.n, [s for rank, s in selected if rank <= cutoff])
        if sum(1 << len(block) for block in blocks) > budget:
            continue
        columns = [lift((a, int(j == i)) for j, a in enumerate(dual)) for i in range(F.n)]
        changed = QuadraticMap.interpolate(F.n, F.m, lambda y: F.value(compose(y, columns)))
        status, y, stats = _span_chart(changed, target, blocks, budget)
        if status != "OUTSIDE":
            x = None if y is None else compose(y, columns)
            if x is not None and F.value(x) != target:
                raise ArithmeticError("intrinsic chart lift failed")
            return status, x, dict(cutoff=cutoff, block_sizes=list(map(len, blocks)), **stats)
    return "OUTSIDE", None, {}


def joint_product(F, target):
    """Budget the entire construction, including charts for many prescribed bits."""
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    scopes = _scopes(F)
    if any(not s and (F.constant ^ target) >> j & 1 for j, s in enumerate(scopes)):
        return "UNSAT", None, {}
    budget = (F.n + F.m + 2)**3
    # Prefer the most local equations possible, then relax monotonically to singletons.
    for threshold in sorted({0, *(s.bit_count() for s in scopes)}, reverse=True):
        fibers = _chart_fibers(F, target, scopes, threshold, budget)
        if fibers is None:
            continue
        if not fibers and F.n:
            return "UNSAT", None, dict(threshold=threshold)
        status, x, peak = _joint_indicator(F, target, fibers, budget)
        if status != "OUTSIDE":
            return status, x, dict(threshold=threshold, local_models=list(map(len, fibers)),
                                   peak_terms=peak)
    status, x, stats = intrinsic_product(F, target)
    if status != "OUTSIDE":
        return status, x, dict(intrinsic=stats)
    status, x, stats = intrinsic_product(F, target, radicals=True)
    if status != "OUTSIDE":
        return status, x, dict(radicals=stats)
    for width in range(min(F.n, budget.bit_length()-1), 1, -1):
        groups = [range(i, min(i+width, F.n)) for i in range(0, F.n, width)]
        status, x, stats = _span_chart(F, target, groups, budget)
        if status != "OUTSIDE":
            return status, x, dict(width=width, **stats)
    return "OUTSIDE", None, {}
