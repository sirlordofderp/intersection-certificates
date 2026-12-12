"""Recover SAT witnesses from a bounded-impact coded prediction.
Little-endian masks. The code reads N positions, never a hidden SAT oracle.
"""
from itertools import product
from math import isqrt


def parameters(b):
    if b < 1:
        raise ValueError('positive message length required')
    p = max(5, 2*b+1)
    while any(p % j == 0 for j in range(2, isqrt(p)+1)):
        p += 2
    return p, 1 << p.bit_length()


def polynomial(coeff, x, p):
    y = 0
    for c in reversed(coeff):
        y = (y*x + c) % p
    return y


def characters(p, w):
    return [sum(((i & j).bit_count() % 2) << j for j in range(w)) for i in range(p)]


def encode(b, message):
    p,w = parameters(b)
    blocks = characters(p,w)
    coef = [(message >> i) & 1 for i in range(b)]
    return sum(blocks[polynomial(coef,x,p)] << (x*w) for x in range(p))


def linear(rows, n, p):
    # Solve a consistent rectangular system. Set all free coordinates to zero.
    pivots = {}
    for a in rows:
        for j in range(n):
            if not a[j]:
                continue
            if j not in pivots:
                inv = pow(a[j],-1,p)
                pivots[j] = [z*inv % p for z in a]
                break
            a = [(v-a[j]*u) % p for v,u in zip(a,pivots[j])]
        else:
            if a[-1]:
                return None
    answer = [0]*n
    for j in sorted(pivots, reverse=True):
        row = pivots[j]
        answer[j] = (row[-1]-sum(u*v for u,v in zip(row[:-1],answer))) % p
    return answer


def decode(b, word):
    p,w = parameters(b)
    if word < 0 or word.bit_length() > p*w:
        raise ValueError('word outside code length')
    blocks = characters(p,w)
    # Nearest inner label, followed by Welch-Berlekamp interpolation.
    t = p//4
    rows = []
    for x in range(p):
        block = (word >> (w*x)) & ((1 << w)-1)
        y = min(range(p),key=lambda i:(block ^ blocks[i]).bit_count())
        powers = [pow(x,j,p) for j in range(b+t)]
        rows.append(powers+[-y*a % p for a in powers[:t]]+[y*powers[t] % p])
    coeff = linear(rows, b+2*t, p)
    if coeff is None:
        return None
    numerator = coeff[:b+t]
    locator = coeff[b+t:]+[1]
    f = [0]*b
    for j in reversed(range(b)):
        f[j] = numerator[t+j]
        if f[j] > 1:
            return None
        for k,c in enumerate(locator):
            numerator[j+k] = (numerator[j+k]-f[j]*c) % p
    if any(numerator):
        return None
    message = sum(z << i for i,z in enumerate(f))
    return message if (word ^ encode(b,message)).bit_count() <= p*w//16 else None


def satisfies(clauses, message):
    return all(any(bool((message >> (abs(lit)-1)) & 1) == (lit>0)
                   for lit in clause) for clause in clauses)


def read_centers(b, clauses, predict, impacts, t, cap):
    """List checked candidate messages. Caller supplies valid impact bounds.
    None means the heavy-bit budget was exceeded. An empty list is inconclusive.
    """
    p,w = parameters(b)
    if t<0 or cap<0 or any(a<0 for a in impacts):
        raise ValueError('negative parameter')
    radius = p*w//16
    heavy = [i for i,c in enumerate(impacts) if max(1,t)*c > radius]
    if len(heavy)>cap:
        return None
    messages = set()
    for setting in product((0,1),repeat=len(heavy)):
        seed = sum(bit << j for bit,j in zip(setting,heavy))
        message = decode(b,predict(seed))
        if message is not None and satisfies(clauses,message):
            messages.add(message)
    return sorted(messages)
