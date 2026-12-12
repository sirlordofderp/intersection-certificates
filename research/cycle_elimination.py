"""Exact elimination for an even cycle and two alternating side clauses.

Raw forbidden bits in order are (a_i,b_i) for each edge (i,i+1), followed
by c_i in vertex order. Side clauses take the even and odd positions of c.
"""
from itertools import combinations

from affine_elimination import flat
from parity_sat import parity
from quadratic_witness import compose


def _raw(n, word):
    if n < 6 or n % 2 or not 0 <= word < 1 << (3*n):
        raise ValueError("expected 3n bits for even n at least six")
    a = [(word >> (2*i)) & 1 for i in range(n)]
    b = [(word >> (2*i+1)) & 1 for i in range(n)]
    h = [1 ^ a[i] ^ (word >> (2*n+i) & 1) for i in range(n)]
    return a, b, h


def residual(n, raw):
    """The block is satisfiable iff this (2n-1)-bit discrepancy is nonzero."""
    a, b, h = _raw(n, raw)
    edge = sum((1 ^ b[i] ^ a[(i+1) % n]) << i for i in range(n))
    side = sum((h[i] ^ h[0] ^ (i & 1)) << (n+i-1) for i in range(1, n))
    return edge | side


def encode(n, flags):
    """Right inverse of residual. Zero flags forbid all private solutions."""
    if not 0 <= flags < 1 << (2*n-1):
        raise ValueError("too many flags")
    raw = sum((1 ^ (flags >> i & 1)) << (2*i+1) for i in range(n))
    raw |= 1 << (2*n)
    raw |= sum((1 ^ (i & 1) ^ (flags >> (n+i-1) & 1)) << (2*n+i) for i in range(1, n))
    if residual(n, raw) != flags:
        raise ArithmeticError("invalid cycle encoding")
    return raw


def valid(n, raw, x):
    a, b, _ = _raw(n, raw)
    return (all((x >> i & 1) != a[i] or (x >> ((i+1) % n) & 1) != b[i] for i in range(n))
            and all(any((x >> i & 1) != (raw >> (2*n+i) & 1)
                        for i in range(j, n, 2)) for j in (0, 1)))


def private_word(n, raw):
    a, _, _ = _raw(n, raw)
    if not residual(n, raw):
        return None
    shift = sum((v ^ 1) << i for i, v in enumerate(a))

    def candidates():
        yield 0
        for i in range(n):
            w = 0
            for j in range(n):
                w |= 1 << ((i+j) % n)
                yield w
        for i, j in combinations(range(n), 2):
            yield (1 << i) | (1 << j)

    for y in candidates():
        if valid(n, raw, y ^ shift):
            return y ^ shift
    raise ArithmeticError("no interval or pair witness")


def compile_cycles(width, systems):
    """Return one affine forbidden flat per block on shared controls."""
    flats = []
    for n, raw, cols in systems:
        if len(cols) != width:
            raise ValueError("wrong number of controls")
        base = residual(n, raw)
        changes = [residual(n, raw ^ col) ^ base for col in cols]
        row = [(sum((v >> i & 1) << j for j, v in enumerate(changes)), base >> i & 1)
               for i in range(2*n-1)]
        reduced = flat(row)
        if reduced is not None:
            flats.append(reduced)
    return flats


def _slice(width, flats):
    """Two-sided at mass <= 1. Otherwise stream only the remaining controls."""
    def size(rows):
        r = flat(rows)
        return 0 if r is None else 1 << (width-len(r))

    from shared_targets import avoid_flats
    # For mass exactly one, disjointness proves coverage and any positive
    # pair overlap suffices for conditional recovery.
    mass = sum(size(row) for row in flats)
    if mass <= 1 << width:
        y = avoid_flats(width, flats)
        return y, "count"
    for y in range(1 << width):
        if all(any(parity(y & a) != b for a, b in row) for row in flats):
            return y, "enumerate"
    return None, "enumerate"


def solve_cycles(width, systems):
    """Return SAT/UNSAT, shared control, private words and path taken."""
    systems = list(systems)
    flats = compile_cycles(width, systems)
    y, method = _slice(width, flats)
    if y is None:
        return "UNSAT", None, [], method
    words = []
    for n, raw, cols in systems:
        b = raw ^ compose(y, cols)
        x = private_word(n, b)
        if x is None or not valid(n, b, x):
            raise ArithmeticError("invalid reconstruction")
        words.append(x)
    return "SAT", y, words, method


def signed_cycles(names, clauses):
    """Use six-cycles through width eleven and larger cycles for longer clauses."""
    by_name = {x: i for i, x in enumerate(names)}
    if len(by_name) != len(names) or any(x <= 0 for x in names):
        raise ValueError("use distinct positive variable identifiers")
    systems = []
    for clause in clauses:
        n = max(6, (len(clause)+4)//4*2)
        constant = 0
        cols = [0]*len(names)
        for j, v in enumerate(clause):
            constant |= int(v < 0) << j
            cols[by_name[abs(v)]] |= 1 << j
        raw = encode(n, constant)
        systems.append((n, raw, [encode(n, constant ^ x) ^ raw if x else 0 for x in cols]))
    return systems
