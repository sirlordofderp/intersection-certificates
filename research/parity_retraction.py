"""Ten-bit SAT encoding and constructive simultaneous parity retractions."""

from itertools import product
from functools import reduce
from operator import xor

from affine_shortfall import BinaryField, representatives
from parity_sat import insert, reduce_row


def multiply32(x, y):
    value = 0
    while y:
        if y & 1:
            value ^= x
        x = (x << 1) ^ (37 if x & 16 else 0)
        y >>= 1
    return value


def codebooks():
    books = [[], []]
    for x in range(32):
        cube = multiply32(x, multiply32(x, x))
        books[0].append(x | (cube << 5))
        books[1].append(x | ((multiply32(2, cube) ^ x ^ 4) << 5))
    return books


# Squarefree monomials of the interpolated symbol bit in ten coordinates.
SYMBOL_MASKS = (1, 2, 16, 128, 256, 512, 5, 9, 33, 513, 6, 34, 66, 130, 514,
                12, 36, 260, 516, 72, 264, 48, 272, 160, 288, 192, 384)


def symbol_polynomial(w):
    return sum(w & mask == mask for mask in SYMBOL_MASKS) % 2


def cubic_certificate(forms):
    """Return the block, shared displacement and two parity-zero anchors."""
    j = next((i for i, h in enumerate(forms) if h), None)
    if j is None or any(h < 0 or h >= 1024 for h in forms):
        raise ValueError("expected a nonzero ten-bit block parity")
    local = forms[j]
    books = [set(book) for book in codebooks()]
    for d in (43, 46, 51, 52, 63, 68, 69, 131, 259, 515):
        if (local & d).bit_count() % 2:
            anchors = [next(w for w in sorted(book) if (w ^ d) in book and
                            (local & w).bit_count() % 2 == 0) for book in books]
            return j, d, *anchors
    raise ArithmeticError("independent common differences failed")


def cubic_pin(forms, target, words, certificate):
    j, d, a0, a1 = certificate
    if len(forms) != len(words) or target not in (0, 1):
        raise ValueError("invalid encoded pin")
    mismatch = (target + sum((h & w).bit_count() for h, w in zip(forms, words))) % 2
    w = words[j]
    changed = a0 ^ (symbol_polynomial(w) * (a0 ^ a1)) ^ ((1 - (forms[j] & w).bit_count()%2) * d)
    out = list(words)
    out[j] ^= mismatch * (w ^ changed)
    return out


def encode_with_books(n, clauses, width, books):
    """Truth-table CNF on the actual block bits, with no gate variables."""
    allowed = set(books[0] + books[1])

    def exclude(blocks, words):
        return tuple((-1 if word >> k & 1 else 1) * (width * block + k + 1)
                     for block, word in zip(blocks, words) for k in range(width))

    for block in range(n):
        for word in range(1 << width):
            if word not in allowed:
                yield exclude([block], [word])
    for clause in clauses:
        literals = sorted(set(clause))
        if any(t == 0 or abs(t) > n for t in literals):
            raise ValueError("invalid literal")
        if any(-t in literals for t in literals):
            continue
        blocks = [abs(t) - 1 for t in literals]
        for values in product(*(books[int(t < 0)] for t in literals)):
            yield exclude(blocks, values)


def encoded_cnf(n, clauses):
    """Compile signed clauses, with width-three sources giving width at most 30."""
    return encode_with_books(n, clauses, 10, codebooks())


def share_books(b):
    """Store evaluations at nonzero field elements. The logical bit is P(0)."""
    if b < 0:
        raise ValueError("negative movement budget")
    field = BinaryField(2*b+2)
    bits = field.size.bit_length()-1
    books = [[], []]
    for secret in (0, 1):
        for tail in product(range(field.size), repeat=b):
            word = 0
            for j in range(1, field.size):
                value = 0
                for coeff in reversed((secret, *tail)):
                    value = field.mul(value, j) ^ coeff
                word |= value << (bits*(j-1))
            books[secret].append(word)
    return (field.size-1)*bits, books


def share_chart(b):
    """Linear interpolation mask for the low bit at zero, and the section of one."""
    if b < 0:
        raise ValueError("negative movement budget")
    field = BinaryField(2*b+2)
    bits = field.size.bit_length()-1
    mask = 0
    for j in range(1, b+2):
        weight = 1
        for k in range(1, b+2):
            if j != k:
                weight = field.mul(weight, field.mul(k, field.inv(j ^ k)))
        for bit in range(bits):
            if field.mul(weight, 1 << bit) & 1:
                mask |= 1 << ((j-1)*bits+bit)
    section = sum(1 << (i*bits) for i in range(field.size-1))
    return mask, section


def shared_pin(forms, target, shares, certificate, chart):
    """Each ten-bit block is stored as ten separate evaluation words."""
    mask, section = chart
    if len(shares) != len(forms) or any(len(block) != 10 for block in shares):
        raise ValueError("expected ten shared bits per block")
    base = [sum(((s & mask).bit_count()%2) << j for j,s in enumerate(block)) for block in shares]
    changed = cubic_pin(forms, target, base, certificate)
    if sum((h & w).bit_count() for h,w in zip(forms, base)) % 2 == target:
        return shares
    return [[section if w >> j & 1 else 0 for j in range(10)] for w in changed]


def separated_cnf(n, clauses):
    """Compose both encodings with a growing distance budget and polynomial output."""
    clauses = [tuple(c) for c in clauses]
    if any(len(c) > 3 for c in clauses):
        raise ValueError("expected a width-three source")
    length = 2+n+sum(1+sum(1+abs(t).bit_length() for t in c) for c in clauses)
    b = 0
    while True:
        bits = (2*(b+1)+1).bit_length()
        if 30*((1 << bits)-1)*bits > length.bit_length()-1:
            break
        b += 1
    base = encoded_cnf(n, clauses)
    if not b:
        return 10*n, b, base
    width, books = share_books(b)
    return 10*n*width, b, encode_with_books(10*n, base, width, books)


def image(columns, word):
    return reduce(xor, (c for j, c in enumerate(columns) if word >> j & 1), 0)


def transversal_certificate(columns, q):
    """Columns are grouped by block. Each symbol must affinely span its block."""
    if q < 0 or any(x < 0 or x.bit_length() > q for block in columns for x in block):
        raise ValueError("syndrome column outside declared dimension")
    chosen, _ = representatives([[(v, j) for j, v in enumerate(block)] for block in columns])
    return tuple(sorted(chosen)) if len(chosen) == q else None


def repair(columns, q, target, symbol_books, words, blocks):
    """Recode within each current symbol. blocks is a precomputed transversal.

    symbol_books[i] is the explicit word list for the symbol of words[i].
    """
    if not (len(words) == len(columns) == len(symbol_books)) or not 0 <= target < 1 << q:
        raise ValueError("invalid block list or target")
    if any(w not in book for w, book in zip(words, symbol_books)):
        raise ValueError("word outside its symbol")
    current = [image(cols, w) for cols, w in zip(columns, words)]
    residual = reduce(xor, current, target)
    if not residual:
        return list(words)
    options = [[(image(columns[i], w) ^ current[i], w) for w in symbol_books[i]] for i in blocks]
    selected, _ = representatives(options)
    if len(selected) != q:
        raise ValueError("certificate or symbol span hypothesis failed")
    pivots = {}
    for color, (direction, _) in selected.items():
        insert(direction, 1 << color, pivots)
    remainder, toggles = reduce_row(residual, 0, pivots)
    if remainder:
        raise ValueError("target outside certified span")
    result = list(words)
    for color, (_, word) in selected.items():
        if toggles >> color & 1:
            result[blocks[color]] = word
    return result
