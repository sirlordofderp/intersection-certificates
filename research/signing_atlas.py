"""All signings of a fixed incidence pattern satisfying the two-surplus test."""
from itertools import combinations, product

from affine_shortfall import representatives
from target_cover import TargetCover
from target_layers import layered_zeros
from parity_sat import parity


def finish_layers(cover):
    """Close the exceptional list using at most width+1 homogeneous layers.

    Cost is polynomial in input size plus the sum of the local alphabet sizes.
    """
    w = max(map(len, cover.groups))
    zeros, layers = layered_zeros(cover.d, cover.polynomials, w)
    bound = 1+cover.d+sum(2**len(g)-len(g)-1 for g in cover.groups)
    if (zeros is None or len(zeros) > bound or max(layers) > bound
            or (cover.exceptions is not None and zeros != cover.exceptions)):
        raise ArithmeticError("layer theorem failed")
    cover.exceptions = zeros
    return layers


def _signed_witness(cover, raw):
    # A satisfiable selection can be augmented until all n variables are
    # used. At most two are then used more than once. Guess just those.
    for count in range(3):
        for group in combinations(range(cover.n), count):
            fixed = sum(1 << j for j in group)
            for bits in product((0, 1), repeat=count):
                word = sum(bit << j for j, bit in zip(group, bits))
                clauses = []
                for g in cover.groups:
                    remaining = []
                    for j in g:
                        key = cover.entries[j]
                        desired = 1 ^ (raw >> j & 1)
                        if not key & fixed:
                            remaining.append((key, desired))
                        elif parity(word & key) == desired:
                            break
                    else:
                        clauses.append(remaining)
                if len(clauses) > cover.n-count:
                    continue
                selected, _ = representatives(clauses)
                if len(selected) == len(clauses):
                    word |= sum(key for key, val in selected.values() if val)
                    if not cover.valid(word, raw):
                        raise ArithmeticError("matching recovery failed")
                    return word
    return None


class SigningAtlas:
    """Variables use 1..n with n = number of nonempty clauses minus two.

    A set offset bit denotes a negative occurrence. Choices of signs are
    independent even at repeated occurrences.
    """
    def __init__(self, scopes):
        self.scopes = [tuple(g) for g in scopes]
        n = len(self.scopes)-2
        if any(not 1 <= j <= n for g in self.scopes for j in g):
            raise ValueError("invalid variable index")
        c = TargetCover([[1 << (j-1) for j in g] for g in self.scopes])
        self.cover = c
        self.layers = finish_layers(c)
        self.repairs = {}
        self.holes = []
        for t in c.exceptions:
            x = _signed_witness(c, c.offset(t))
            if x is None:
                self.holes.append(t)
            else:
                self.repairs[t] = x
        self.unsat_count = len(self.holes) << n

    def solve(self, signed):
        formula = [tuple(c) for c in signed]
        if [tuple(map(abs, c)) for c in formula] != self.scopes:
            raise ValueError("not a signing of these scopes")
        raw = sum(1 << j for j, x in enumerate(x for c in formula for x in c) if x < 0)
        c = self.cover
        t = c.target(raw)
        if t in self.holes:
            return "UNSAT", None
        if t in self.repairs:
            delta = raw ^ c.offset(t)
            shift = sum((delta >> c.entries.index(1 << j) & 1) << j for j in range(c.n))
            x = self.repairs[t] ^ shift
        else:
            x = c.recover(raw)
        if x is None or not all(any((x >> (abs(j)-1) & 1) == (j > 0) for j in row)
                                for row in formula):
            raise ArithmeticError("invalid original signed witness")
        return "SAT", x
