"""Witness-preserving high-polar-rank padding for explicit Boolean quadratic maps."""
from quadratic_witness import QuadraticMap


def tower_mul(d, x, y):
    """Multiply in the fixed binary Artin–Schreier tower of degree d (a power of two)."""
    if not x or not y:
        return 0
    if d == 1:
        return x & y
    k = d // 2
    mask = (1 << k) - 1
    a, b = x & mask, x >> k
    c, f = y & mask, y >> k
    ac = tower_mul(k, a, c)
    bf = tower_mul(k, b, f)
    # theta^2 = theta + e, where the top basis element e has absolute trace one.
    low = ac ^ tower_mul(k, 1 << (k-1), bf)
    high = tower_mul(k, a ^ b, c ^ f) ^ ac
    return low | (high << k)


def padding_value(s, outputs, z):
    """Pack a nonsplit binary norm and the first output bits of u²v over GF(2^s)."""
    u, v = z & ((1 << s)-1), z >> s
    u2 = tower_mul(s, u, u)
    v2 = tower_mul(s, v, v)
    norm = u2 ^ tower_mul(s, u, v) ^ tower_mul(s, 1 << (s-1), v2)
    mask = tower_mul(s, u2, v) & ((1 << outputs)-1)
    return norm | (mask << s)


def high_rank_padding(F, target, *, half_degree=None):
    """Return a quadratic target whose solutions are precisely (x,0) for F(x)=target.

    The minimum nonzero scalar polar rank is at least 2*s-2, where s is the
    chosen half-degree. The default s is linear in the explicit dimensions.
    """
    if target < 0 or target.bit_length() > F.m:
        raise ValueError("invalid quadratic target")
    s = half_degree
    if s is None:
        s = 1 << (max(2, F.n + F.m)-1).bit_length()
    if s < 2 or s & (s-1) or F.m > s:
        raise ValueError("half-degree must be a power of two >= 2 covering the output count")
    pad = QuadraticMap.interpolate(2*s, s+F.m, lambda z: padding_value(s, F.m, z))
    linear = [a << s for a in F.linear]
    linear.extend(pad.linear)
    pairs = {p: a << s for p, a in F.pairs.items()}
    pairs.update({(i+F.n, j+F.n): a for (i, j), a in pad.pairs.items()})
    return QuadraticMap(F.n+2*s, F.m+s, F.constant << s, linear, pairs), target << s
