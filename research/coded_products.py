"""Embed vector quadratics in products of Reed–Muller evaluation forms."""
from itertools import combinations

from parity_sat import indices, parity
from quadratic_witness import QuadraticMap, small_masks


def product_map(n, rows):
    """Each row enforces z = (u + a)(v + b), with linear masks z,u,v."""
    pairs = {}
    linear = [0]*n
    constant = 0
    for k, (z, u, a, v, b) in enumerate(rows):
        flag = 1 << k
        if a and b:
            constant |= flag
        for i in indices(z ^ (v if a else 0) ^ (u if b else 0) ^ (u & v)):
            linear[i] ^= flag
        for i in indices(u):
            for j in indices(v):
                if i != j:
                    key = min(i, j), max(i, j)
                    pairs[key] = pairs.get(key, 0) ^ flag
    return QuadraticMap(n, len(rows), constant, linear, pairs)


def _summands(F, target):
    # Zero as a linear mask represents a constant-one operand in this list.
    terms = [[] for _ in range(F.m)]
    for j in indices(F.constant ^ target):
        terms[j].append((0, 0))
    for i, value in enumerate(F.linear):
        for j in indices(value):
            terms[j].append((1 << i, 0))
    for (i, k), value in F.pairs.items():
        for j in indices(value):
            terms[j].append((1 << i, 1 << k))
    return terms


def encode(F, target, s):
    """Return the number of inputs and row descriptions. The low F.n bits decode."""
    if s < 1 or target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid layer or target")
    length = 1 << (2*s)
    low = list(small_masks(2*s, s-1))
    middle = [sum(1 << j for j in subset) for subset in combinations(range(2*s), s)]
    n = F.n
    rows = []
    for terms in _summands(F, target):
        if len(terms) > len(middle):
            raise ValueError("middle layer too small for this equation")
        left = n
        right = left + len(low)
        shares = right + len(low)
        n = shares + length - 1
        for x in range(length):
            z = 1 << (shares+x) if x < length-1 else ((1 << (length-1))-1) << shares
            noise = sum(1 << j for j, mask in enumerate(low) if x & mask == mask)
            u, v = noise << left, noise << right
            a = b = 0
            for mask, (p, q) in zip(middle, terms):
                if x & mask == mask:
                    u ^= p
                    a ^= int(p == 0)
                opposite = (length-1) ^ mask
                if x & opposite == opposite:
                    v ^= q
                    b ^= int(q == 0)
            rows.append((z, u, a, v, b))
    return n, rows


def holds(rows, word):
    return all(parity(z & word) == ((parity(u & word) ^ a) & (parity(v & word) ^ b))
               for z, u, a, v, b in rows)


def factors(rows):
    """Scalar GF(3) feasibility indicators for the same product equations."""
    from fibre_projection import spectrum
    from ternary_transfer import add_term
    result = []
    for z, u, a, v, b in rows:
        # Transform in formal coordinates first, then substitute linear masks.
        truth = [int((x & 1) == ((((x >> 1) & 1) ^ a) & ((x >> 2) ^ b)))
                 for x in range(8)]
        row = {}
        for i, c in spectrum(truth, [1, 2, 4]).items():
            mask = (z if i & 1 else 0) ^ (u if i & 2 else 0) ^ (v if i & 4 else 0)
            add_term(row, mask, c)
        result.append(row)
    return result
