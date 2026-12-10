"""Exhaust the two-variable, two-dimensional Boolean-table control over GF(2)."""

from itertools import product


IDENTITY = (1, 2)
ZERO = (0, 0)


def apply_matrix(columns, vector):
    image = 0
    for bit, column in enumerate(columns):
        if vector & (1 << bit):
            image ^= column
    return image


def multiply(left, right):
    return tuple(apply_matrix(left, column) for column in right)


def failure_product(tables, clause):
    value = IDENTITY
    for literal in clause:
        table = tables[abs(literal) - 1]
        if literal > 0:
            table = tuple(x ^ y for x, y in zip(IDENTITY, table))
        value = multiply(value, table)
    return value


def recover(tables, vector):
    assignment = []
    for table in tables:
        projection = apply_matrix(table, vector)
        assignment.append(bool(projection))
        if projection:
            vector = projection
        # If projection is zero, the complementary projection is vector itself.
    return assignment


def main():
    matrices = list(product(range(4), repeat=2))
    clauses = ((1,), (-1,), (2,), (-2,)) + tuple(product((1, -1), (2, -2)))
    checked = accepted = 0
    for left, right in product(matrices, repeat=2):
        tables = (left, right)
        if any(multiply(table, table) != table for table in tables):
            continue
        if multiply(left, right) != multiply(right, left):
            continue
        for mask in range(1 << len(clauses)):
            formula = [clause for i, clause in enumerate(clauses) if mask & (1 << i)]
            checked += 1
            if any(failure_product(tables, clause) != ZERO for clause in formula):
                continue
            accepted += 1
            for start in (1, 2, 3):
                bits = recover(tables, start)
                assert all(any(bits[abs(t) - 1] == (t > 0) for t in c) for c in formula)
    assert (checked, accepted) == (10240, 368)
    print(f"{checked} pairs checked, {accepted} accepted, {3 * accepted} witnesses checked")


if __name__ == "__main__":
    main()
