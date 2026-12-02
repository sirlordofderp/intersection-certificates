"""A finite certificate for an obstruction to degree-three Boolean ideal closure.

Encode x_i (Nx)_i = 0 in the squarefree quotient over GF(2). A permitted
step multiplies a known relation by one variable if the multilinearized
result stays within the degree budget. Linear combination is unrestricted.
The optional joint step permits cancellation across different multipliers
before enforcing the budget. This is a stronger operator.
"""
from itertools import combinations
import json


def insert(pivots, polynomial):
    while polynomial:
        column = polynomial.bit_length() - 1
        if column not in pivots:
            pivots[column] = polynomial
            return True
        polynomial ^= pivots[column]
    return False


def rank(rows):
    pivots = {}
    for row in rows:
        insert(pivots, row)
    return len(pivots)


class Squarefree:
    def __init__(self, n, degree):
        # Only the features of degrees through d+1 are materialized.
        features = [sum(1 << i for i in js) for k in range(min(n, degree+1) + 1)
                    for js in combinations(range(n), k)]
        self.index = {s: j for j, s in enumerate(features)}
        self.bound = sum(s.bit_count() <= degree for s in features)
        self.low_mask = (1 << self.bound) - 1
        self.variables = range(n)
        self.images = [[1 << self.index[s | (1 << i)] for s in features[:self.bound]]
                       for i in self.variables]

    def multiply(self, i, polynomial):
        out = 0
        while polynomial:
            term = polynomial & -polynomial
            out ^= self.images[i][term.bit_length()-1]
            polynomial ^= term
        return out

    def generators(self, rows):
        for i, row in enumerate(rows):
            q = 0
            for j in self.variables:
                if row >> j & 1:
                    q ^= 1 << self.index[(1 << i) | (1 << j)]
            yield q

    def lifts(self, space, joint):
        groups = [self.variables] if joint else [[i] for i in self.variables]
        for group in groups:
            yield [self.multiply(i, p) for i in group for p in space]


def derive(algebra, rows, joint):
    basis = {}
    for q in algebra.generators(rows):
        insert(basis, q)
    while True:
        old = list(basis.values())
        for products in algebra.lifts(old, joint):
            high = {}
            for p in products:
                # Use row combinations to cancel every degree-(d+1) term.
                while p.bit_length() > algebra.bound:
                    leading = p.bit_length() - 1
                    if leading not in high:
                        high[leading] = p
                        break
                    p ^= high[leading]
                else:
                    insert(basis, p)
        if len(old) == len(basis):
            return old


def certificate(rows, probe, degree, joint=False):
    algebra = Squarefree(len(rows), degree)
    space = derive(algebra, rows, joint)
    dimension = rank(space)
    if dimension != len(space) or rank([*space, *algebra.generators(rows)]) != dimension:
        raise ArithmeticError("generator containment failed")
    # Check the claimed upper bound on derivability independently using
    # dim((U+X) intersect P_d) = dim(U+X) - rank(high-degree projection X).
    for products in algebra.lifts(space, joint):
        high_dim = rank(p & ~algebra.low_mask for p in products)
        if rank([*space, *products]) - high_dim != dimension:
            raise ArithmeticError("space is not closed")
    linear = sum(1 << algebra.index[1 << i] for i in algebra.variables if probe >> i & 1)
    consequence = rank([*space, linear]) == dimension
    return dict(degree=degree, joint_cancellation=joint, dimension=dimension,
                contains_probe=consequence)


def main():
    # Coordinates 0..6 form a directed implication cycle when both guards
    # vanish. On an odd-probe model each of the last two guards must vanish.
    coupling = [2, 3, 1, 1, 3, 2, 1]
    probe = 23
    rows = [(1 << i) ^ (1 << ((i+1) % 7)) ^ (c << 7) for i, c in enumerate(coupling)]
    rows += [probe, probe]
    models = [x for x in range(1 << len(rows))
              if all(not (x >> i & 1) or not ((a & x).bit_count() & 1) for i, a in enumerate(rows))]
    if any((probe & x).bit_count() & 1 for x in models):
        raise ArithmeticError("counterexample probe is attainable")
    tests = [certificate(rows, probe, 2), certificate(rows, probe, 3),
             certificate(rows, probe, 4), certificate(rows, probe, 3, joint=True)]
    if [t["contains_probe"] for t in tests] != [False, False, True, True]:
        raise ArithmeticError("unexpected obstruction profile")
    print(json.dumps(dict(matrix=rows, probe=probe, models=len(models),
                          model_span_dimension=rank(models), closed_spaces=tests), indent=2))


if __name__ == "__main__":
    main()
