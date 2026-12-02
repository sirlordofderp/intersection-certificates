"""Exhaustive, deliberately exponential oracles for directed affine SAT.

Rows are packed little endian: bit n*i+j is the matrix entry N[i,j].
There are three independent calculations: row evaluation on assignments,
permutation expansion of principal determinants, and rainbow circuit
enumeration by summing columns of [N | I] over GF(2).
"""
from collections import Counter
from itertools import permutations, product
import json
from random import Random


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def require(condition, **case):
    if not condition:
        raise AssertionError(case)


class SmallOracles:
    def __init__(self, n):
        self.n = n
        self.size = 1 << n
        self.indices = [tuple(bits(x)) for x in range(self.size)]
        self.parity = [x.bit_count() % 2 for x in range(self.size)]
        self.odd = [sum(1 << a for a in range(self.size) if self.parity[a & x])
                    for x in range(self.size)]
        self.choices = sorted(((x, y) for x in range(1, self.size) for y in range(self.size)
                               if not x & y), key=lambda p: p[0].bit_count() + p[1].bit_count())
        # One bit per principal subset in each stored support. Updating one
        # row only changes n input bits, so all updates reuse the same table.
        terms = [[sum(1 << (n*i + j) for i, j in zip(subset, perm))
                  for perm in permutations(subset)] for subset in self.indices]
        self.minors = [sum(1 << s for s, monomials in enumerate(terms)
                           if sum(matrix & term == term for term in monomials) % 2)
                       for matrix in range(1 << (n*n))]

    def pack(self, rows):
        return sum(row << (self.n * i) for i, row in enumerate(rows))

    def rows(self, matrix):
        return [(matrix >> (self.n * i)) & (self.size - 1) for i in range(self.n)]

    def truth(self, rows):
        return [x for x in range(self.size)
                if all(not self.parity[rows[i] & x] for i in self.indices[x])]

    def rainbow(self, matrix):
        """Enumerate inclusion-minimal, color-respecting dependencies of [N | I]."""
        columns = [sum(((matrix >> (self.n*i + j)) & 1) << i for i in range(self.n))
                   for j in range(self.n)]
        column_sum = [0] * self.size
        for x in range(1, self.size):
            low = x & -x
            column_sum[x] = column_sum[x ^ low] ^ columns[low.bit_length()-1]
        circuits = []
        for x, y in self.choices:
            if column_sum[x] == y:
                support = x | (y << self.n)
                if not any(c & support == c for c in circuits):
                    circuits.append(support)
        return [c & (self.size - 1) for c in circuits]

    def probes(self, points):
        mask = 0
        for point in points:
            mask |= self.odd[point]
        return mask

    def determinant_probes(self, matrix):
        """Produce actual odd witnesses from gained principal minors."""
        rows = self.rows(matrix)
        old = self.minors[matrix]
        witness = {}
        kernels = {}
        for a in range(1, self.size):
            for i in range(self.n):
                gain = self.minors[matrix ^ (a << (self.n*i))] & ~old
                if not gain:
                    continue
                s = (gain & -gain).bit_length() - 1
                if s not in kernels:
                    # A singular square matrix made nonsingular by a one-row
                    # change has exactly one nonzero binary kernel vector.
                    null = [x for x in range(1, self.size) if x & s == x and
                            all(not self.parity[x & rows[j]] for j in self.indices[s])]
                    require(len(null) == 1, matrix=matrix, subset=s)
                    kernels[s] = null[0]
                x = kernels[s]
                require(self.parity[a & x], matrix=matrix, probe=a, witness=x)
                witness[a] = x
                break
        return witness


def check_single(table):
    total_positive = circuits_seen = common_models = 0
    dimension_histogram = Counter()
    for matrix in range(len(table.minors)):
        points = table.truth(table.rows(matrix))
        expected = table.probes(points)
        circuits = table.rainbow(matrix)
        require(all(x in points for x in circuits), matrix=matrix)
        require(table.probes(circuits) == expected, matrix=matrix, oracle="rainbow")
        witnesses = table.determinant_probes(matrix)
        require(sum(1 << a for a in witnesses) == expected, matrix=matrix, oracle="minor")
        require(all(x in points for x in witnesses.values()), matrix=matrix, oracle="witness")
        total_positive += len(witnesses)
        common_models += len(points)
        circuits_seen += len(circuits)
        # The missing probes form the annihilator of the model span.
        annihilator_size = table.size - len(witnesses)
        require(annihilator_size & (annihilator_size - 1) == 0, matrix=matrix)
        dimension_histogram[str(table.n + 1 - annihilator_size.bit_length())] += 1
    return dict(order=table.n, matrices=len(table.minors), probes=len(table.minors)*table.size,
                attainable_probes=total_positive, models=common_models, rainbow_circuits=circuits_seen,
                model_span_dimension=dict(sorted(dimension_histogram.items())))


def check_multiple(table):
    """Compare raw signed clauses with compatible selections of the SAME rows."""
    n = table.n
    size = table.size
    rng = Random(140454)
    fixtures = [
        [[(1 << i, 1)] for i in range(n)],
        [[(1 << i, i % 2), (0, 0), (0, 1)] for i in range(n)],
        [[(1 << i, 0), (1 << i, 0), (1 << i, 1)] for i in range(n)],
        [[(1 << i, 0), (1 << ((i+1) % n), 1)] for i in range(n)],
    ]
    for _ in range(128):
        fixtures.append([[(1 << i, rng.randrange(2))] +
                         [(rng.randrange(size), rng.randrange(2)) for _ in range(rng.randrange(4))]
                         for i in range(n)])
    checks = 0
    matrix_cache = {}
    for clauses in fixtures:
        origin = sum(c[0][1] << i for i, c in enumerate(clauses))
        physical = {z for z in range(size) if all(any(table.parity[a & z] == b for a, b in c)
                                                  for c in clauses)}
        rows = [sorted({a ^ ((b ^ table.parity[a & origin]) << i) for a, b in c})
                for i, c in enumerate(clauses)]
        witnesses = {}
        for selection in product(*rows):
            matrix = table.pack(selection)
            if matrix not in matrix_cache:
                matrix_cache[matrix] = table.determinant_probes(matrix)
            witnesses.update(matrix_cache[matrix])
        for a in range(size):
            for rhs in (0, 1):
                if table.parity[a & origin] == rhs:
                    found = origin
                elif a in witnesses:
                    found = origin ^ witnesses[a]
                else:
                    found = None
                expected = any(table.parity[a & z] == rhs for z in physical)
                require((found is not None) == expected, clauses=clauses, probe=(a, rhs))
                if found is not None:
                    require(found in physical and table.parity[a & found] == rhs,
                            clauses=clauses, probe=(a, rhs), witness=found)
                checks += 1
    return dict(signed_systems=len(fixtures), affine_probes=checks)


def check_color_obstruction():
    """Forgetting which two rows share a color creates a spurious minor."""
    small = SmallOracles(3)
    rows, probe = [3, 5, 7], 1
    changed = [*rows[:2], rows[2] ^ probe]
    # In the row representation [I; N] the transversal condition permits
    # one row per coordinate. This triple uses both rows of color 1.
    dropped_colors = [2, rows[1], rows[2]]
    dropped_after = [2, changed[1], changed[2]]
    all_rows = 1 << 7
    old = small.minors[small.pack(rows)]
    new = small.minors[small.pack(changed)]
    require(small.truth(rows) == [0, 2] and not new & ~old, matrix=rows)
    require(not small.minors[small.pack(dropped_colors)] & all_rows and
            small.minors[small.pack(dropped_after)] & all_rows, row_change=changed)
    return dict(matrix=rows, probe=probe, updated_row=2, models=[0, 2],
                uncolored_minor_before=dropped_colors, uncolored_minor_after=dropped_after)


def main():
    table = SmallOracles(4)
    print(json.dumps(dict(single=check_single(table), multi=check_multiple(table),
                          color_obstruction=check_color_obstruction()), indent=2))


if __name__ == "__main__":
    main()
