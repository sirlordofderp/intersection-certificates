"""Recover a checked 3-CNF witness from a promised Boolean moment oracle.

Masks index squarefree spin monomials. mean(mask) must give the exact rational
moment. A failed attempt never certifies UNSAT.
"""
from fractions import Fraction

from local_selector import holds, normalize


def multiply(matrix, vector):
    return [sum((a*b for a,b in zip(row,vector)),Fraction()) for row in matrix]


def recover_moments(n, clauses, depth, rank_cap, mean):
    if depth<2 or rank_cap<1:
        raise ValueError("need depth >= 2 and a positive rank budget")
    rows = normalize(n,clauses)
    cache = {}
    def get(mask):
        if mask not in cache:
            if mask.bit_count()>2*depth:
                raise AssertionError("moment query above declared depth")
            cache[mask] = Fraction(mean(mask))
        return cache[mask]

    basis = [0]
    inverse = [[Fraction(1)]]
    def done(outcome, reason, witness=None):
        return outcome,witness,dict(reason=reason,rank=len(basis),queries=len(cache))

    if get(0)!=1:
        return done("OUTSIDE","unnormalized")
    # A positive literal is true at spin +1. Its failure projector is (1-s)/2.
    for row in rows:
        terms = [(0,1)]
        for k in row:
            bit = 1 << (abs(k)-1)
            terms += [(mask ^ bit,c*(-1 if k>0 else 1)) for mask,c in terms]
        if sum(c*get(mask) for mask,c in terms):
            return done("OUTSIDE","clause has nonzero expected failure")

    for level in range(1,depth+1):
        previous = tuple(basis)
        seen = set(previous)
        for s in previous:
            for i in range(n):
                mask = s ^ (1 << i)
                if mask in seen:
                    continue
                seen.add(mask)
                col = [get(t ^ mask) for t in basis]
                coeff = multiply(inverse,col)
                delta = 1-sum(a*b for a,b in zip(col,coeff))
                if delta < 0:
                    return done("OUTSIDE","negative Gram pivot")
                if not delta:
                    continue
                if len(basis)==rank_cap:
                    return done("OUTSIDE","rank cap")
                inverse = [[a+u*v/delta for a,v in zip(row,coeff)] + [-u/delta]
                           for row,u in zip(inverse,coeff)] + [[-v/delta for v in coeff]+[1/delta]]
                basis.append(mask)
        if len(previous)!=len(basis):
            continue

        # Keep one nonzero common eigenspace component of the constant vector.
        vector = [Fraction(1)] + [Fraction()]*(len(basis)-1)
        model = 0
        for i in range(n):
            bit = 1 << i
            products = [sum(c*get(t ^ s ^ bit) for s,c in zip(basis,vector)) for t in basis]
            shifted = multiply(inverse,products)
            plus = [a+b for a,b in zip(vector,shifted)]
            if any(plus):
                vector = plus
                model |= bit
            else:
                vector = [a-b for a,b in zip(vector,shifted)]
                if not any(vector):
                    return done("OUTSIDE","inconsistent projection")
        if holds(rows,model):
            return done("SAT","flat",model)
        return done("OUTSIDE","final signed check failed")
    status,witness,info = done("OUTSIDE","nonflat")
    # Under the PSD promise this newly independent degree-d column certifies
    # that all sign patterns on its support have strictly positive local mass.
    info["new_support"] = [i+1 for i in range(n) if basis[-1] >> i & 1]
    return status,witness,info
