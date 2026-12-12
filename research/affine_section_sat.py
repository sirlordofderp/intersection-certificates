"""Signed SAT as existence of an affine right inverse inside one hyperplane.

Every compiled instance has an explicit degree-at-most-two pinned inverse.
Bit 0 is the root. First-half bits x are followed by their partners y.
"""
from itertools import combinations

from quadratic_witness import QuadraticMap, compose


def compile_sections(clauses):
    """Return the paired map, occurrence layers and opposite-literal edges.

    The nonempty-clause convention is enforced here. Handle empty clauses
    before compilation, or replace them by contradictory units.
    """
    formula = [tuple(c) for c in clauses]
    if not formula or any(not c for c in formula) or any(t == 0 for c in formula for t in c):
        raise ValueError("expected one or more nonempty signed clauses")
    literals = [0]
    layers = []
    for c in formula:
        layers.append(list(range(len(literals), len(literals)+len(c))))
        literals.extend(c)
    conflicts = [(i, j) for i, j in combinations(range(1, len(literals)), 2)
                 if literals[i] == -literals[j]]
    m = len(literals)+len(conflicts)
    columns = [0]*(2*m)
    pairs = {(i, i+m): 1 << i for i in range(m)}
    previous = 1
    for layer in layers:
        for j in layer:
            columns[j] = previous
        previous = sum(1 << i for i in layer)
    columns[m] = previous
    for k, edge in enumerate(conflicts, len(literals)):
        pairs[edge] = 1 << k
    return QuadraticMap(2*m, m, 0, columns, pairs), layers, conflicts


def inverse_word(compiled, target, leaders=None):
    """Choose one occurrence per layer. Independent choices give an affine inverse."""
    F, layers, edges = compiled
    m = F.m
    if target < 0 or target.bit_length() > m:
        raise ValueError("invalid target")
    if leaders is None:
        leaders = [layer[0] for layer in layers]
    if len(leaders) != len(layers) or any(i not in row for i, row in zip(leaders, layers)):
        raise ValueError("invalid occurrence selection")
    x = (1 << m)-2
    y = 0
    prev = 0
    for layer, i in zip(layers, leaders):
        # The output at the previous leader fixes the sum of this layer.
        bit = ((target >> prev) ^ (len(layer)-1)) & 1
        if not bit:
            x ^= 1 << i
        prev = i
    y |= (target >> prev) & 1
    for layer, i in zip(layers, leaders):
        for j in layer:
            if j != i:
                y |= (((target >> j) ^ (target >> i)) & 1) << j
    for k, (i, j) in enumerate(edges, m-len(edges)):
        y |= (((target >> k) ^ ((x >> i) & (x >> j))) & 1) << k
    word = x | (y << m)
    if word & 1 or F.value(word) != target:
        raise ArithmeticError("pinned recovery failed")
    return word


def from_model(compiled, clauses, model):
    F, layers, _ = compiled
    leaders = [next(i for i, t in zip(row, c) if model[abs(t)] == (t > 0))
               for row, c in zip(layers, clauses)]
    origin = inverse_word(compiled, 0, leaders)
    return origin, [origin ^ inverse_word(compiled, 1 << j, leaders) for j in range(F.m)]


def certified(F, origin, columns):
    """Exact by degree-two interpolation, for a supplied affine map."""
    if len(columns) != F.m or any(v < 0 or v.bit_length() > F.n or v & 1
                                  for v in [origin, *columns]):
        return False
    samples = [0, *(1 << j for j in range(F.m))]
    samples.extend((1 << i) | (1 << j) for i, j in combinations(range(F.m), 2))
    return all(F.value(origin ^ compose(t, columns)) == t for t in samples)


def recover_model(compiled, clauses, origin, columns):
    F, layers, _ = compiled
    if not certified(F, origin, columns):
        raise ValueError("uncertified affine section")
    varying = 0
    for v in columns:
        varying |= v
    model = {abs(t): False for c in clauses for t in c}
    for layer, c in zip(layers, clauses):
        j = next(t for i, t in zip(layer, c) if varying >> i & 1)
        model[abs(j)] = j > 0
    if not all(any(model[abs(t)] == (t > 0) for t in c) for c in clauses):
        raise ArithmeticError("section failed the original signed formula")
    return model
