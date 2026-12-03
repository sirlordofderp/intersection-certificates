"""Encode a quadratic target with a selector and two affinely spanning graphs."""
from itertools import combinations

from quadratic_witness import QuadraticMap


def full_span_target(F, target):
    """Return a zero target. Its fiber is empty or affinely spans every input coordinate."""
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid target")
    monomials = list(combinations(range(F.n),2))
    r = len(monomials)
    width = F.n+r
    selector = 2*width
    linear = [0]*(selector+1)
    pairs = {}
    residual = [*F.linear, *(F.pairs.get(p,0) for p in monomials)]
    base = F.constant ^ target
    constant = base << (2*r+F.m)
    for copy in (0,1):
        start = copy*width
        for k,(i,j) in enumerate(monomials):
            output = 1 << (copy*r+k)
            linear[start+F.n+k] ^= output
            pairs[start+i,start+j] = output
        shift = 2*r+copy*F.m
        linear[selector] ^= base << shift
        for i,coefficient in enumerate(residual):
            if coefficient:
                pairs[start+i,selector] = coefficient << shift
                if copy:
                    linear[start+i] ^= coefficient << shift
    return QuadraticMap(selector+1,2*r+2*F.m,constant,linear,pairs)


def recover(F, target, point):
    """Extract and check the active original assignment from a verified target witness."""
    width = F.n+F.n*(F.n-1)//2
    start = 0 if point >> (2*width) & 1 else width
    witness = (point >> start) & ((1 << F.n)-1)
    if F.value(witness) != target:
        raise ValueError("active copy does not satisfy the original target")
    return witness


def full_span_cnf(n, clauses):
    """Reduce ordinary signed width-three CNF to width three with full affine span on YES.

    A literal (one-hot mask, bit) holds when the selected variable equals bit.
    Selector one activates the low copy. Extra split variables follow both copies.
    """
    if n < 0:
        raise ValueError("negative variable count")
    selector = 1 << (2*n)
    dimension = 2*n+1
    result = []
    for clause in clauses:
        clause = tuple(clause)
        if len(clause)>3 or any(a<=0 or a.bit_count()!=1 or a.bit_length()>n or b not in (0,1)
                                for a,b in clause):
            raise ValueError("expected an ordinary signed clause of width at most three")
        for copy in (0,1):
            guard = (selector,copy)
            literals = tuple((a << (copy*n),b) for a,b in clause)
            if len(literals)<3:
                result.append((guard,*literals))
            else:
                aux = 1 << dimension
                dimension += 1
                a,b,c = literals
                result.extend(((guard,a,(aux,1)),((aux,0),b,c)))
    return dimension,result
