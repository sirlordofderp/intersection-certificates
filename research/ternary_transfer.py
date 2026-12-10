"""Sparse Walsh functions over GF(3) for two binary registers and signed clauses."""


def add_term(poly, key, coefficient):
    c = (poly.get(key, 0)+coefficient)%3
    if c:
        poly[key] = c
    else:
        poly.pop(key,None)


def unary(y, lo, hi):
    out = {}
    add_term(out,0,2*(lo+hi))
    add_term(out,1 << y,2*(lo-hi))
    return out


def point(poly):
    """A genuine Boolean point at which a nonzero Walsh expansion survives."""
    variables = 0
    for s in poly:
        variables |= s
    word = 0
    while variables:
        bit = variables & -variables
        variables ^= bit
        for value in (0,1):
            restricted = {}
            for s,c in poly.items():
                add_term(restricted,s & ~bit,-c if value and s & bit else c)
            if restricted:
                poly = restricted
                if value:
                    word |= bit
                break
        else:
            raise ArithmeticError("both restrictions of a nonzero Fourier polynomial vanished")
    return word


def product(left, right):
    out = {}
    for s,c in left.items():
        for t,d in right.items():
            add_term(out,s^t,c*d)
    return out


def action(mat,v):
    return ((mat & 3) if v & 1 else 0) ^ ((mat >> 2) if v & 2 else 0)


def regular_probe(tape, tail, cap):
    """Solve arbitrary read patterns with invertible or paired rank-one choices."""
    from fibre_projection import solve_factors
    state, factors = {}, []  # starting label 0 denotes binary vector 1
    alive = {0:1}
    for i,lo,hi in tape:
        images = [[action(mat,v) for v in (1,2,3)] for mat in (lo,hi)]
        if all(0 not in row for row in images):
            offsets = [row[0]-1 for row in images]
            slopes = [(row[1]-row[0])%3 for row in images]
            shift = 0 if slopes[0] == slopes[1] else 1 << i
            state = {s^shift:(c*slopes[0])%3 for s,c in state.items()}
            for s,c in unary(i,*offsets).items():
                add_term(state,s,c)
        elif all(row.count(0)==1 for row in images):
            for s,c in unary(i,*(row.index(0) for row in images)).items():
                add_term(state,s,-c)
            if not state:
                return "UNSAT",None
            factors.append(state)
            if alive is not None:
                alive = product(alive,state)
                if not alive:
                    return "UNSAT",None
                if len(alive) > cap:
                    alive = None
            state = unary(i,*(next(v for v in row if v)-1 for row in images))
        elif all(not any(row) for row in images):
            return "UNSAT",None
        else:
            return "OUTSIDE",None
    rejected = [v-1 for v in (1,2,3) if not (action(tail,v) & 1)]
    if len(rejected)==3:
        return "UNSAT",None
    add_term(state,0,-rejected[0])
    if alive is not None:
        out = product(alive,state)
        return ("SAT",point(out)) if out else ("UNSAT",None)
    return solve_factors([*factors, state], cap)


def solve_fourier(clauses):
    from parity_sat import insert, reduce_row, lift
    from switched_pencil import clause_equations
    names = sorted({abs(t) for c in clauses for t in c})
    if 0 in names:
        raise ValueError("literal zero")
    which = {v:i for i,v in enumerate(names)}
    dense = [tuple((which[abs(t)]+1)*(1 if t>0 else -1) for t in c) for c in clauses]
    pivots = {}
    for absorb in (False, True):
        rows = clause_equations(dense,absorb)
        for row in rows or ():
            if all(t.bit_count() <= 1 for t in row):
                if insert(sum(row), int(0 in row), pivots) == (0,1):
                    return "UNSAT",None
    cap = (2+len(names)+len(clauses))**2
    alive = {0:1}
    for clause in clauses:
        literals = sorted(set(clause))
        if any(-t in literals for t in literals):
            continue
        if len(literals) >= cap.bit_length():
            return "OUTSIDE",None
        failure = {0:1}
        for t in literals:
            mask, sign = reduce_row(1 << which[abs(t)],0,pivots)
            # Indicator of a falsified literal on the affine parameter space.
            factor = {0:2}
            add_term(factor,mask,2 if (t>0) != bool(sign) else -2)
            failure = product(failure, factor)
        success = {s:-c for s,c in failure.items()}
        add_term(success,0,1)
        alive = product(alive,success)
        if not alive:
            return "UNSAT",None
        if len(alive)>cap:
            return "OUTSIDE",None
    free = point(alive)
    word = lift([*pivots.values(), *((1 << j, (free >> j)&1)
                                    for j in range(len(names)) if j not in pivots)])
    if word is None:
        raise ArithmeticError("affine parameter recovery failed")
    model = {v:bool(word >> i & 1) for i,v in enumerate(names)}
    if not all(any(model[abs(t)] == (t>0) for t in c) for c in clauses):
        raise ArithmeticError("Fourier witness failed original clauses")
    return "SAT",model
