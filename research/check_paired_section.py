"""Exhaustive oracles for hidden pairs, higher differences and the one-pin boundary."""

from itertools import combinations
import json
from random import Random

from check_norm_contraction import disguise
from paired_section import (affine_directions, chart_word, compile_pin, diagonal_choice, paired_section,
                            polynomial_section, stable_pin)
from quadratic_core import contract
from quadratic_witness import QuadraticMap, compile_clauses, compose, section


def check_inverse(value, m, certificate):
    point, columns = certificate
    assert len(columns) == m
    for y in range(1 << m):
        assert value(point ^ compose(y, columns)) == y


def diagonals():
    for matrix in range(1 << 16):
        columns = [(matrix >> (4*i)) & 15 for i in range(4)]
        choice = diagonal_choice(columns)
        fixed = [c ^ (b << i) for i, (c, b) in enumerate(zip(columns, choice))]
        assert all(compose(z, fixed) for z in range(1, 16))
    return 1 << 16


def mixed():
    checked = targets = 0
    old_rank = None
    for m in (1, 2, 3, 5, 8, 12):
        for mode in range(4):
            rng = Random(432)
            coeff = {(i, j): rng.getrandbits(m) for i, j in combinations(range(m), 2)
                     if 3*j < mode*m}
            coeff.update({(i, m+i): 1 << i for i in range(m)})
            F = QuadraticMap(2*m, m, 0, [rng.getrandbits(m) for i in range(2*m)], coeff)
            H, t, _, _ = disguise(F, 0, rng)
            assert not contract(H, t)[1]
            if m == 12 and mode == 3:
                old_rank = len(section(H))
                assert old_rank < m
            check_inverse(H.value, m, paired_section(H))
            checked += 1
            targets += 1 << m
    rng = Random(8812)
    successes = 0
    for _ in range(160):
        m = rng.randint(1, 3)
        n = 2*m+rng.randint(0, 1)
        F = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for i in range(n)],
                         {p: rng.getrandbits(m) for p in combinations(range(n), 2)})
        candidate = paired_section(F)
        if candidate is not None:
            check_inverse(F.value, m, candidate)
            successes += 1
    return dict(paired=checked, all_targets=targets, variables=24, origin_greedy_rank=old_rank,
                shifted_rank=12, unpromised=160, certified_unpromised=successes)


def anf(data):
    table = list(data)
    bit = 1
    while bit < len(table):
        for x in range(len(table)):
            if x & bit:
                table[x] ^= table[x ^ bit]
        bit *= 2
    return {x: c for x, c in enumerate(table) if c}


def higher():
    rng = Random(75983)
    for _ in range(100):
        n, m = rng.randrange(1, 7), rng.randrange(1, 4)
        data = [rng.getrandbits(m) for x in range(1 << n)]
        directions = affine_directions(n, m, anf(data))
        valid = set()
        for v in range(1 << n):
            changes = [data[x ^ v] ^ data[x] for x in range(1 << n)]
            if all(mask.bit_count() <= 1 for mask in anf(changes)):
                valid.add(v)
        assert valid == {compose(i, directions) for i in range(1 << len(directions))}
    degrees = []
    for m in (3, 4, 5):
        n = 2*m
        linear = [rng.getrandbits(m) for _ in range(n)]
        table = [rng.getrandbits(m) for _ in range(1 << m)]
        if not anf(table).get((1 << m)-1):
            table[-1] ^= 1
        def mix(k):
            basis = [1 << j for j in range(k)]
            for _ in range(6*k):
                i, j = rng.sample(range(k), 2)
                basis[i] ^= basis[j]
            return basis
        inputs, outputs, shift = mix(n), mix(m), rng.getrandbits(n)
        def raw(word):
            z = compose(word, inputs) ^ shift
            x, y = z & ((1 << m)-1), z >> m
            return compose((x & y) ^ table[x] ^ compose(z, linear), outputs)
        terms = anf(raw(x) for x in range(1 << n))
        degrees.append(max(k.bit_count() for k in terms))
        check_inverse(raw, m, polynomial_section(n, m, terms))
    assert degrees == [3, 4, 5]
    return dict(random_differences=100, hidden_degrees=degrees)


def pin_counts():
    cases = 0
    for n, h in [(0, 1), (1, 0), (1, 1), (2, 0)]:
        for coeff in range(1 << (h*(n+1))):
            F = QuadraticMap(n, h, coeff & ((1 << h)-1),
                             [(coeff >> (h*(j+1))) & ((1 << h)-1) for j in range(n)], {})
            for target in range(1 << h):
                G, root = compile_pin(F, target)
                H = stable_pin(F, target)
                assert not contract(H, 0)[1]
                check_inverse(G.value, G.m, paired_section(G))
                for label in range(1 << n):
                    for out in range(1 << G.m):
                        word = chart_word(F, target, label, out)
                        assert G.value(word) == out
                        if out == 0:
                            assert (not word & root) == (F.value(label) == target)
                for system, mask, shift in [(G, root, 1), (H, 0, 0)]:
                    counts = [0]*(1 << n)
                    for word in range(1 << system.n):
                        if not word & mask and system.value(word) == 0:
                            counts[word % (1 << n)] += 1
                    assert counts == [(F.value(z) == target) << (n + 2*(n+h) + shift)
                                      for z in range(1 << n)]
                cases += 1
    return cases


def signed():
    cases = [[(1,-2,3), (2,), (-3,)], [()], [], [(1,), (-1,)],
             [(1, 2, -3, 1), (1, -2), (2, -1)]]
    totals = []
    for formula in cases:
        F = compile_clauses(3, [[(1 << (abs(t)-1), int(t > 0)) for t in c] for c in formula])
        G, pin = compile_pin(F, 0)
        H = stable_pin(F, 0)
        assert not contract(H, 0)[1]
        # All controls and leaves zero. Source and its complement occupy the low bits.
        projected = []
        for z in range(1 << F.n):
            point = chart_word(F, 0, z, 0)
            assert G.value(point) == 0 and (not point & pin) == (F.value(z) == 0)
            word = z | ((((1 << F.n)-1) ^ z) << F.n)
            assert not word & pin
            assert (H.value(word) == 0) == (G.value(word) == 0) == (F.value(z) == 0)
            if H.value(word) == 0:
                projected.append(z & 7)
        truth = [x for x in range(8) if all(any((x >> (abs(t)-1) & 1) == (t > 0)
                                                for t in c) for c in formula)]
        assert sorted(projected) == truth
        totals.append(len(truth))
    return totals


if __name__ == "__main__":
    print(json.dumps(dict(binary_matrices=diagonals(), sections=mixed(), higher=higher(),
                          full_pin_enumerations=pin_counts(), signed_models=signed()), indent=2))
