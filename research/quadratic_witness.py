"""Coordinated witnesses for explicit vector quadratic maps over GF(2)."""
from itertools import combinations

from affine_elimination import flat, solve as solve_flats
from affine_shortfall import satisfies
from parity_sat import indices, insert, lift, parity, reduce_row


def compose(mask, columns):
    value = 0
    for i in indices(mask):
        value ^= columns[i]
    return value


def small_masks(n, degree):
    for k in range(min(n, degree)+1):
        for subset in combinations(range(n), k):
            yield sum(1 << i for i in subset)


class QuadraticMap:
    """Coefficients are output bit masks in squarefree algebraic normal form."""
    def __init__(self, n, m, constant, linear, pairs):
        self.n, self.m, self.constant = n, m, constant
        self.linear = tuple(linear)
        self.pairs = {(i, j): a for (i, j), a in pairs.items() if a}
        if (n < 0 or m < 0 or len(self.linear) != n
                or any(a < 0 or a.bit_length() > m for a in (constant, *self.linear, *pairs.values()))
                or any(not 0 <= i < j < n for i, j in pairs)):
            raise ValueError("invalid quadratic coefficients")

    def value(self, x):
        y = self.constant ^ compose(x, self.linear)
        for (i, j), a in self.pairs.items():
            if x >> i & 1 and x >> j & 1:
                y ^= a
        return y

    @classmethod
    def interpolate(cls, n, m, value):
        """The supplied function must have coordinate degree at most two."""
        base = value(0)
        linear = [value(1 << i) ^ base for i in range(n)]
        pairs = {(i, j): value((1 << i) | (1 << j)) ^ base ^ linear[i] ^ linear[j]
                 for i, j in combinations(range(n), 2)}
        return cls(n, m, base, linear, pairs)

    def polar_rows(self, h):
        columns = [0]*self.n
        for (i, j), a in self.pairs.items():
            if h >> i & 1:
                columns[j] ^= a
            if h >> j & 1:
                columns[i] ^= a
        rows = [0]*self.m
        for i, column in enumerate(columns):
            for j in indices(column):
                rows[j] |= 1 << i
        return rows


def kernel(n, masks):
    rows = flat((v, 0) for v in masks)
    pivots = {v.bit_length()-1 for v, _ in rows}
    return [(1 << j) | sum(1 << (v.bit_length()-1) for v, _ in rows if v >> j & 1)
            for j in range(n) if j not in pivots]


def section(F):
    """Pairs (independent output increment, physical input direction) at origin."""
    restrictions, pivots, patch = [], {}, []
    while len(patch) < F.m:
        basis = kernel(F.n, restrictions)
        for mask in small_masks(len(basis), 2):
            h = compose(mask, basis)
            a = F.value(h) ^ F.constant
            if reduce_row(a, 0, pivots)[0]:
                insert(a, h, pivots)
                patch.append((a, h))
                restrictions.extend(F.polar_rows(h))
                break
        else:
            break
    return patch


def blocked_polar(F, patch):
    """A scalar output combination constant on the failed extension space."""
    character = kernel(F.m, [a for a, _ in patch])[0]
    rows = [0]*F.n
    for (i, j), a in F.pairs.items():
        if parity(a & character):
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    return character, len(flat((v, 0) for v in rows))


def feature(y, m):
    bits = [*indices(y)]
    value = 1 | (y << 1)
    for i, j in combinations(bits, 2):
        value |= 1 << (1+m+j*(j-1)//2+i)
    return value


def quadratic_decoder(F):
    """Return a certified right inverse for *all* targets, or None.

    Gaussian reduction extends the input label linearly to output features.
    The degree-four check certifies the resulting polynomial on its whole cube.
    """
    pivots = {}
    for x in small_masks(F.n, 4):
        insert(feature(F.value(x), F.m), x, pivots)
    decoder = QuadraticMap.interpolate(F.m, F.n,
        lambda y: reduce_row(feature(y, F.m), 0, pivots)[1])
    if all(F.value(decoder.value(y)) == y for y in small_masks(F.m, 4)):
        return decoder
    return None


def _sample_graph(F, target, mixed, stop_on_witness):
    outputs, ambiguity = {}, {}
    width = 1+F.m+F.m*(F.m-1)//2
    for x in small_masks(F.n, 4):
        y = F.value(x)
        if stop_on_witness and y == target:
            return x, None
        encoding = feature(y, F.m)
        if mixed:
            for i in indices(x):
                encoding |= (y ^ target) << (width+i*F.m)
        rem, label = insert(encoding, x, outputs)
        if not rem:
            insert(label, 0, ambiguity)
    rem, point = reduce_row(feature(target, F.m), 0, outputs)
    return None, None if rem else (point, [v for v, _ in ambiguity.values()])


def affine_fiber_bound(F, target, *, mixed=True):
    """Keep quadratic output features and target-vanishing input/output products."""
    return _sample_graph(F, target, mixed, False)[1]


def algebraic_search(F, target):
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid output target")
    original, base, columns = F, 0, [1 << j for j in range(F.n)]
    stats = dict(restrictions=0, last_section_rank=0, sampled_witness=False)
    while True:
        pivots = {}
        patch = section(F)
        for a, h in patch:
            insert(a, h, pivots)
        stats["last_section_rank"] = len(pivots)
        rem, point = reduce_row(target ^ F.constant, 0, pivots)
        if rem:
            point, allowed = _sample_graph(F, target, True, True)
            stats["sampled_witness"] = point is not None
        if not rem or point is not None:
            witness = base ^ compose(point, columns)
            if original.value(witness) != target:
                raise ArithmeticError("invalid quadratic witness")
            return "SAT", witness, stats
        if allowed is None:
            return "UNSAT", None, stats
        offset, directions = allowed
        if len(directions) == F.n:
            decoder = quadratic_decoder(F)
            if decoder is not None:
                witness = base ^ compose(decoder.value(target), columns)
                if original.value(witness) != target:
                    raise ArithmeticError("decoder lift failed")
                return "SAT", witness, stats
            character, rank = blocked_polar(F, patch)
            stats.update(stalled_character=character, stalled_polar_rank=rank)
            return "OUTSIDE", None, stats
        base ^= compose(offset, columns)
        columns = [compose(v, columns) for v in directions]
        F = QuadraticMap.interpolate(len(columns), original.m,
                                     lambda x: original.value(base ^ compose(x, columns)))
        stats["restrictions"] += 1


def _partition_flats(F, target, budget):
    if target < 0 or target.bit_length() > F.m or budget < 0:
        raise ValueError("invalid quadratic target or flat budget")
    prepared, deferred, needed = [], [], 0
    for j in range(F.m):
        q = QuadraticMap(F.n, 1, (F.constant >> j) & 1, [(a >> j) & 1 for a in F.linear],
                         {ij: 1 for ij, a in F.pairs.items() if (a >> j) & 1})
        cuts = []
        while True:
            directions = kernel(F.n, cuts)
            row = None
            for h in directions:
                form, = q.polar_rows(h)
                if any(parity(form & v) for v in directions):
                    row = form
                    break
            if row is None:
                break
            cuts.append(row)
        pieces = 1 << len(cuts)
        if needed + pieces > budget:
            deferred.append(j)
            continue
        needed += pieces
        prepared.append((q, (target >> j) & 1, cuts, directions))
    clauses = []
    for q, rhs, cuts, directions in prepared:
        for syndrome in range(1 << len(cuts)):
            coset = [(v, (syndrome >> i) & 1) for i, v in enumerate(cuts)]
            base = lift(coset)
            value = q.value(base)
            normal = lift([(v, value ^ q.value(base ^ v)) for v in directions])
            bad = flat([*coset, (normal, value ^ rhs ^ 1 ^ parity(normal & base))])
            if bad is not None:
                clauses.append([(v, b ^ 1) for v, b in bad])
    return clauses, deferred


def flat_presentation(F, target, budget):
    """Return a full flat presentation if the sum of the scalar piece bounds fits."""
    clauses, deferred = _partition_flats(F, target, budget)
    return None if deferred else clauses


def _solve_before_guarded_projection(F, target, initial=None):
    status, witness, stats = algebraic_search(F, target) if initial is None else initial
    if status != "OUTSIDE":
        return status, witness, stats
    clauses, deferred = _partition_flats(F, target, (F.n+F.m+1)**2)
    if len(deferred) == F.m:
        stats["conversion"] = "PIECE_LIMIT"
        return "OUTSIDE", None, stats
    status, witness, elimination = solve_flats(F.n, clauses)
    stats.update(conversion=len(clauses), elimination=elimination, deferred=len(deferred))
    if status == "SAT" and deferred:
        # Keep one true literal of every converted clause throughout this affine slice.
        guards = [next(v for v, b in clause if parity(v & witness) == b) for clause in clauses]
        directions = kernel(F.n, guards)
        stats["safe_slice_codimension"] = F.n-len(directions)
        def pack(y):
            return sum(((y >> j) & 1) << i for i, j in enumerate(deferred))
        residual = QuadraticMap.interpolate(len(directions), len(deferred),
            lambda u: pack(F.value(witness ^ compose(u, directions))))
        residual_status, local, _ = algebraic_search(residual, pack(target))
        if residual_status != "SAT":
            # Other witnesses of the converted subsystem may give different slices.
            return "OUTSIDE", None, stats
        witness ^= compose(local, directions)
    if witness is not None and F.value(witness) != target:
        raise ArithmeticError("flat bridge failed original quadratic equations")
    return status, witness, stats


def _solve_before_norm_contraction(F, target, initial=None):
    status, witness, stats = _solve_before_guarded_projection(F, target, initial)
    if status == "OUTSIDE":
        from guarded_projection import guarded_solve, joint_product, map_rows, product_probe
        status, witness, projection = guarded_solve(F.n, map_rows(F, target))
        stats["guarded_projection"] = projection
        if status == "OUTSIDE":
            status, witness, product = product_probe(F, target)
            stats["product_probe"] = product
        if status == "OUTSIDE":
            status, witness, chart = joint_product(F, target)
            stats["joint_product"] = chart
        if witness is not None and F.value(witness) != target:
            raise ArithmeticError("guarded projection failed original target")
    return status, witness, stats


def _solve_before_pfaffian(F, target):
    initial = algebraic_search(F, target)
    if initial[0] != "OUTSIDE":
        return initial
    from norm_contraction import contract
    residual, offset, columns, removed = contract(F, target)
    if removed:
        status, y, details = _solve_before_norm_contraction(residual, target)
        if status != "OUTSIDE":
            witness = None if y is None else offset ^ compose(y, columns)
            if witness is not None and F.value(witness) != target:
                raise ArithmeticError("norm contraction failed original target")
            return status, witness, dict(initial[2], norm_contraction=dict(removed=removed, residual=details))
    status, witness, stats = _solve_before_norm_contraction(F, target, initial)
    if removed:
        stats["norm_contraction"] = dict(removed=removed, residual=details)
    return status, witness, stats


def solve(F, target, *, degree=3):
    """Use a fixed maximum consequence degree on each unresolved residual."""
    if degree < 3:
        raise ValueError("degree must be at least three")
    status, witness, stats = _solve_before_pfaffian(F, target)
    if status != "OUTSIDE":
        return status, witness, stats
    from cubic_slice import degree_slice
    from pfaffian_slice import pfaffian_slice
    current, offset, columns = F, 0, [1 << i for i in range(F.n)]
    steps = []
    while status == "OUTSIDE":
        step = pfaffian_slice(current, target)
        method = "pfaffian"
        if step is None:
            step = degree_slice(current, target, degree)
            method = "cubic" if degree == 3 else f"degree_{degree}"
        if step is None:
            break
        point, basis = step
        if point is None:
            steps.append((method, "contradiction"))
            status = "UNSAT"
            break
        steps.append((method, current.n-len(basis)))
        reduced = QuadraticMap.interpolate(len(basis), current.m,
                       lambda x: current.value(point ^ compose(x,basis)))
        offset ^= compose(point, columns)
        columns = [compose(b, columns) for b in basis]
        current = reduced
        status, local, _ = _solve_before_pfaffian(current, target)
        if local is not None:
            witness = offset ^ compose(local, columns)
            if F.value(witness) != target:
                raise ArithmeticError("quadratic slice failed original target")
    if steps:
        stats["coefficient_steps"] = steps
    if status == "OUTSIDE":
        from quadratic_core import solve_core
        status, local, core = solve_core(current, target)
        if status != "OUTSIDE" or core["steps"]:
            stats["quadratic_core"] = core
        if status == "OUTSIDE" and core["inputs"] >= 2*core["outputs"]:
            from paired_section import paired_residual
            local = paired_residual(current, target)
            if local is not None:
                status = "SAT"
                stats["paired_section"] = True
        if local is not None:
            witness = offset ^ compose(local, columns)
            if F.value(witness) != target:
                raise ArithmeticError("core lift failed original target")
    return status, witness, stats


def compile_clauses(n, clauses):
    """Quadratize the product of false literal bits; new gate outputs must be zero."""
    dimension, gates = n, []
    if n < 0:
        raise ValueError("negative dimension")
    for clause in clauses:
        literals = tuple(clause)
        if any(v < 0 or v.bit_length() > n or b not in (0, 1) for v, b in literals):
            raise ValueError("invalid literal")
        if not literals:
            gates.append(((0, 1), (0, 1), 0))
            continue
        acc = literals[0]
        for lit in literals[1:-1]:
            out = 1 << dimension
            dimension += 1
            gates.append((acc, lit, out))
            acc = (out, 0)
        gates.append((acc, literals[-1] if len(literals) > 1 else (0, 1), 0))

    def value(x):
        y = 0
        for i, ((a, b), (c, d), out) in enumerate(gates):
            bit = ((parity(a & x) ^ b) & (parity(c & x) ^ d)) ^ int(bool(out & x))
            y |= bit << i
        return y
    return QuadraticMap.interpolate(dimension, len(gates), value)


def solve_clauses(n, clauses):
    clauses = [tuple(c) for c in clauses]
    status, x, stats = solve(compile_clauses(n, clauses), 0)
    if x is not None:
        x &= (1 << n)-1
        if not satisfies(clauses, x):
            raise ArithmeticError("lift failed original affine clauses")
    return status, x, stats
