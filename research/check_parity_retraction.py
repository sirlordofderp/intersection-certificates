"""Finite certificates, independent truth tables, and the dense original target."""
import json
from collections import Counter
from itertools import combinations, product
from random import Random

from check_full_span_target import truth_sweep
from block_profiles import block_representatives, restore, solve_profiles, substitute
from parity_retraction import (codebooks, cubic_certificate, cubic_pin, encoded_cnf, encode_with_books, repair,
                              separated_cnf, share_books, share_chart, shared_pin, transversal_certificate)
from quadratic_witness import QuadraticMap


def pivots(values):
    basis = []
    for v in values:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return basis


def finite_tables():
    books = codebooks()
    # Independent polynomial long multiplication, followed by long division.
    def field(x, y):
        z = 0
        for j in range(5):
            if y & (1 << j):
                z ^= x << j
        while z.bit_length() > 5:
            z ^= 0b100101 << (z.bit_length() - 6)
        return z
    for x in range(32):
        c = field(field(x, x), x)
        assert books[0][x] == x + 32*c
        assert books[1][x] == x + 32*(field(2, c) ^ x ^ 4)
    assert books[0][0] == 0 and books[1][0] == 128
    merged = set(books[0] + books[1])
    assert len(merged) == 64
    min_size, min_rank = 32, 10
    for h in range(1, 1024):
        for book, side in product(books, range(2)):
            fiber = [v for v in book if (v & h).bit_count() % 2 == side]
            min_size = min(min_size, len(fiber))
            min_rank = min(min_rank, len(pivots(v ^ fiber[0] for v in fiber)))
    overlap = max(len(merged & {v ^ d for v in merged}) for d in range(1, 1024))
    assert (min_size, min_rank, overlap) == (12, 9, 10)
    return dict(oriented_symbol_slices=4092, minimum_size=min_size,
                minimum_affine_rank=min_rank, max_nonzero_overlap=overlap)


def compiler():
    books = list(map(set, codebooks()))
    cases = [[], [()], [(1,)], [(-1,)], [(1, -1)], [(1, 1), (-1,)]]
    for formula in cases:
        # Each generated clause on one block forbids exactly one 10-bit word.
        forbidden = set()
        for clause in encoded_cnf(1, formula):
            if not clause:
                forbidden.update(range(1024))
            else:
                assert sorted(abs(t) for t in clause) == list(range(1, 11))
                forbidden.add(sum(1 << (abs(t)-1) for t in clause if t < 0))
        for w in range(1024):
            symbol = int(w in books[1])
            expected = w in books[symbol] and all(any((t > 0) == symbol for t in c) for c in formula)
            assert (w not in forbidden) == expected
    # Independently unpack every forbidden triple for a mixed signed source clause.
    banned = set()
    for c in encoded_cnf(3, [(1, -2, 3)]):
        if len(c) == 30:
            assert sorted(abs(t) for t in c) == list(range(1, 31))
            word = sum(1 << (abs(t)-1) for t in c if t < 0)
            banned.add(tuple((word >> i) & 1023 for i in (0, 10, 20)))
    assert banned == set(product(books[0], books[1], books[0]))
    return dict(one_block_assignments=len(cases)*1024, forbidden_triples=len(banned))


def repairs():
    books = codebooks()
    rng = Random(71112)
    count = 0
    cubic = 0
    for h in range(1, 1024):
        cert = cubic_certificate([h, 7])
        for label, target in product(range(2), repeat=2):
            for w in books[label]:
                words = [w, books[1-label][w % 32]]
                out = cubic_pin([h, 7], target, words, cert)
                assert out[0] in books[label] and out[1] == words[1]
                assert ((h & out[0]).bit_count() + (7 & out[1]).bit_count())%2 == target
                if ((h & w).bit_count() + (7 & words[1]).bit_count())%2 == target:
                    assert out == words
                cubic += 1
    for q in [1, 2, 3, 5, 16, 48]:
        columns = [[rng.getrandbits(q) for _ in range(10)] for _ in range(q)]
        for i, block in enumerate(columns):
            block[i % 10] = 1 << i
        certificate = transversal_certificate(columns, q)
        assert certificate is not None
        for trial in range(36):
            labels = [rng.choice(books) for _ in columns]
            words = [rng.choice(book) for book in labels]
            def syndrome(ws):
                total = 0
                for i, w in enumerate(ws):
                    for j in range(10):
                        if w & (1 << j):
                            total ^= columns[i][j]
                return total
            target = rng.getrandbits(q) if trial else syndrome(words)
            out = repair(columns, q, target, labels, words, certificate)
            assert all(w in book for w, book in zip(out, labels)) and syndrome(out) == target
            if target == syndrome(words):
                assert out == words
            count += 1
    # A single full two-dimensional block can realize both pins, although
    # a one-direction-per-block certificate has rank at most one.
    assert transversal_certificate([[1, 2]], 2) is None
    return dict(repairs=count, max_simultaneous_pins=48, cubic_evaluations=cubic)


def dense():
    rng = Random(40)
    n, m = 24, 18
    f = QuadraticMap(n, m, rng.getrandbits(m), [rng.getrandbits(m) for _ in range(n)],
                     {p: rng.getrandbits(m) for p in combinations(range(n), 2)})
    target = f.value(rng.getrandbits(n))
    models = truth_sweep(f, target, 12)
    assert target == 211615 and len(models) == 72 and all(f.value(x) == target for x in models)
    ranks = Counter()
    ruled_out = 0
    for i, side in product(range(n), range(2)):
        kept = [x for x in models if (x >> i & 1) == side]
        lost = set(models) - set(kept)
        basis = pivots(x ^ kept[0] for x in kept)
        ranks[len(basis)] += 1
        kept_diffs = {a ^ b for a, b in combinations(kept, 2)}
        for x, y in combinations(lost, 2):
            d = x ^ y
            if d not in kept_diffs and len(pivots([*basis, d])) == len(basis):
                ruled_out += 1
                break
    assert ruled_out == 48 and ranks == {23: 48}
    return dict(models=len(models), impossible_coordinate_retractions=ruled_out,
                retained_affine_ranks={str(k): v for k, v in sorted(ranks.items())})


def profiles():
    def holds(formula, w):
        return all(any(bool(w >> (abs(t)-1) & 1) == (t > 0) for t in c) for c in formula)
    rng = Random(26031)
    tested = passed = 0
    for _ in range(180):
        formula = [tuple(rng.choice((-1, 1)) * rng.randint(1, 6) for _ in range(rng.randint(1, 3)))
                   for _ in range(rng.randint(3, 14))]
        block = tuple(sorted(rng.sample(range(1, 7), 3)))
        reps = block_representatives(formula, block)
        models = {w for w in range(64) if holds(formula, w)}
        state, answer = solve_profiles(formula, 2, switched=False)
        if state == "SAT":
            assert holds(formula, sum(1 << (i-1) for i, v in answer.items() if v))
        if state == "UNSAT":
            assert not models
        if reps is None:
            continue
        compressed, step = substitute(formula, block, reps)
        outside = 63 ^ sum(1 << (i-1) for i in block)
        small = {w for w in range(64) if holds(compressed, w)}
        assert {w & outside for w in models} == {w & outside for w in small}
        assert all(restore(step, w) in models for w in small)
        tested += 1
        passed += len(small)
    # Recover both hidden blocks from clause supports after a signed permutation.
    formula = list(encoded_cnf(2, [(-1, 2), (1, -2)]))
    names = list(range(1, 21))
    rng.shuffle(names)
    names = [rng.choice((-1, 1))*v for v in names]
    formula = [tuple(names[abs(t)-1] * (1 if t > 0 else -1) for t in c) for c in formula]
    blocks = sorted({tuple(sorted(map(abs, c))) for c in formula if len(c) == 10})
    assert len(blocks) == 2 and not set(blocks[0]).intersection(blocks[1])
    certificates = [(block, block_representatives(formula, block)) for block in blocks]
    history = []
    for block, words in certificates:
        assert words is not None and len(words) == 2
        formula, step = substitute(formula, block, words)
        history.append(step)
    active = sorted({abs(t) for c in formula for t in c})
    assert len(active) == 2
    decoded = set()
    for mask in range(4):
        w = sum((mask >> j & 1) << (v-1) for j, v in enumerate(active))
        if holds(formula, w):
            for step in reversed(history):
                w = restore(step, w)
            raw = sum((bool(w >> (abs(t)-1) & 1) == (t > 0)) << j for j,t in enumerate(names))
            pair = (raw & 1023, raw >> 10)
            assert all(v in sum(codebooks(), []) for v in pair)
            decoded.add(tuple(int(v in codebooks()[1]) for v in pair))
    assert decoded == {(0,0),(1,1)}
    assert solve_profiles([(10**80,)])[1] == {10**80: True}
    # The [7,4,3] Hamming code has full pair projections. No pair of its
    # words agrees outside two coordinates, so a two-bit local repair stalls.
    hamming = []
    for bit in range(3):
        support = [i for i in range(1, 8) if i & (1 << bit)]
        for signs in product((-1,1), repeat=4):
            if signs.count(-1) % 2:
                hamming.append(tuple(i*s for i,s in zip(support, signs)))
    assert holds(hamming, 0) and solve_profiles(hamming, 2, switched=False) == ("OUTSIDE", None)
    return dict(source_formulas=180, successful_candidate_blocks=tested,
                exhaustive_lifts=passed, encoded_variables=[20, len(active)],
                two_bit_hamming_exit="OUTSIDE")


def bounded_movement():
    from affine_shortfall import BinaryField
    field = BinaryField(8)
    words = [[], []]
    for symbol, a, b in product(range(2), range(8), range(8)):
        word = 0
        for j in range(1, 8):
            value = symbol ^ field.mul(j, a ^ field.mul(j, b))
            word |= value << (3*(j-1))
        words[symbol].append(word)
    all_words = words[0] + words[1]
    width, generated = share_books(2)
    assert width == 21 and all(set(x) == set(y) for x,y in zip(generated,words))
    chart = share_chart(2)
    assert all((w & chart[0]).bit_count()%2 == s for s,book in enumerate(words) for w in book)
    assert chart[1] in words[1] and 0 in words[0]
    reverse = {w: s for s, book in enumerate(words) for w in book}
    rng = Random(32006)
    base_books = codebooks()
    for _ in range(64):
        forms = [rng.randrange(1,1024), rng.randrange(1024)]
        cert = cubic_certificate(forms)
        labels = [rng.randrange(2), rng.randrange(2)]
        raw = [rng.choice(base_books[s]) for s in labels]
        start = [[rng.choice(words[w >> j & 1]) for j in range(10)] for w in raw]
        for target in (0, 1):
            out = shared_pin(forms, target, start, cert, chart)
            recovered = [sum(reverse[x] << j for j,x in enumerate(block)) for block in out]
            assert all(w in base_books[s] for w,s in zip(recovered,labels))
            assert sum((h&w).bit_count() for h,w in zip(forms,recovered))%2 == target
            distance = sum((u^v).bit_count() for p,r in zip(start,out) for u,v in zip(p,r))
            if sum((h&w).bit_count() for h,w in zip(forms,raw))%2 == target:
                assert distance == 0
            else:
                assert distance > 2
    short_width, short = share_books(1)
    unary = list(encode_with_books(1, [(1,)], short_width, short))
    forbidden = {sum(1 << (abs(t)-1) for t in c if t < 0) for c in unary}
    assert set(range(1 << short_width)) - forbidden == set(short[1])
    dim, b, clauses = separated_cnf(1, [(1,)])
    assert (dim,b) == (10,0) and list(clauses) == list(encoded_cnf(1, [(1,)]))
    dist = min((x ^ y).bit_count() for x,y in combinations(all_words,2))
    for book in words:
        for i,j in combinations(range(21),2):
            assert len({(w >> i & 1, w >> j & 1) for w in book}) == 4
    assert dist > 2
    return dict(codewords=len(all_words), min_bit_distance=dist, two_bit_symbol_projections=420,
                composed_cubic_repairs=128)


if __name__ == "__main__":
    print(json.dumps(dict(finite_tables=finite_tables(), compiler=compiler(),
                          simultaneous=repairs(), dense=dense(), profiles=profiles(),
                          bounded_movement=bounded_movement()), indent=2))
