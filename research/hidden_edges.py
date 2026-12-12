"""A linear-size 3-CNF separating affine indicator and quadratic phase proofs.

For each edge choose one of four data bits. Auxiliary XOR gates are computed
on raw data, so fixing every address makes the entire extension affine.
"""
from itertools import combinations, product

from parity_sat import lift
from phase_cover import ONE, ZERO, forbidden, valid


def hidden(vcount, edges, charge):
    if not 0 <= charge < 1 << vcount or any(
            not (0 <= u < vcount and 0 <= v < vcount and u != v) for u, v in edges):
        raise ValueError("invalid graph or charge")
    incident = [[j for j, e in enumerate(edges) if v in e] for v in range(vcount)]
    if any(len(row) != 3 for row in incident):
        raise ValueError("expected a cubic loopless graph")
    clauses, gates, blocks = [], [], []
    n = 0

    def new():
        nonlocal n
        n += 1
        return n

    def ban(*literals):
        idx = len(clauses)
        clauses.append(tuple(literals))
        return idx

    E = len(edges)
    data = [[new() for _ in range(4)] for _ in edges]
    addr = [[new() for _ in range(4)] for _ in edges]
    split = [new() for _ in edges]
    invalid = []
    for e, s in enumerate(addr):
        b = split[e]
        empty = (ban(*s[:2], b), ban(*s[2:], -b))
        clash = {(i, j): ban(-s[i], -s[j]) for i, j in combinations(range(4), 2)}
        invalid.append((empty, clash))

    def gate(x, y):
        t = new()
        gates.append((t, "and", x, y))
        return t, ban(-x, -y, t)

    def neq(x, bit):
        return x if not bit else -x

    def eqs(assign):
        return tuple((1 << (a-1), b) for a, b in assign)

    for v, (e, f, g) in enumerate(incident):
        rhs = charge >> v & 1
        Q = set(ONE if rhs else ZERO)
        for a in (e, f, g):
            for x, y in zip(addr[a], data[a]):
                Q.add((1 << (x-1)) | (1 << (y-1)))
        cells = []
        # Disjoint invalid-address regions. Earlier addresses are valid.
        prefixes = [()]
        for a in (e, f, g):
            s = addr[a]
            good = []
            for p in prefixes:
                for mask in range(16):
                    row = p+tuple((x, mask >> i & 1) for i, x in enumerate(s))
                    if mask.bit_count() == 1:
                        good.append(row)
                    elif mask:
                        first = tuple(i for i in range(4) if mask >> i & 1)[:2]
                        cells.append((invalid[a][1][first], eqs(row)))
                    else:
                        for bit in (0, 1):
                            cells.append((invalid[a][0][bit], eqs(row+((split[a], bit),))))
            prefixes = good
        for i, j in product(range(4), repeat=2):
            x, y = data[e][i], data[f][j]
            z = new()
            gates.append((z, "xor", x, y))
            wrong = {(u, w): ban(neq(x, u), neq(y, w), neq(z, 1 ^ u ^ w))
                     for u, w in product(range(2), repeat=2)}
            t, ti = gate(addr[e][i], addr[f][j])
            for k in range(4):
                last = data[g][k]
                h, hi = gate(t, addr[g][k])
                obs = [ban(-h, neq(z, p), neq(last, 1 ^ rhs ^ p)) for p in range(2)]
                a = prefixes[16*i+4*j+k]
                # packing() intersects every listed region with its parent.
                cells.append((ti, eqs(a)))
                a += ((t, 1),)
                cells.append((hi, eqs(a)))
                a += ((h, 1),)
                for u, w in product(range(2), repeat=2):
                    cells.append((wrong[u, w], eqs(a)))
                    cells.append((obs[u ^ w], eqs(a+((x, u), (y, w)))))
        blocks.append((cells, frozenset(Q)))

    def extend(choice, raw):
        if len(choice) != E or any(not 0 <= i < 4 for i in choice):
            raise ValueError("expected one index per edge")
        word = raw & ((1 << (4*E))-1)
        for a, i in enumerate(choice):
            word |= 1 << (addr[a][i]-1)
            word |= int(i >= 2) << (split[a]-1)
        for u, kind, x, y in gates:
            p, q = word >> (x-1) & 1, word >> (y-1) & 1
            word |= (p ^ q if kind == "xor" else p & q) << (u-1)
        return word

    solution = lift((sum(1 << e for e in row), charge >> v & 1)
                    for v, row in enumerate(incident))
    if solution is not None:
        solution = extend([0]*E, sum((solution >> i & 1) << (4*i) for i in range(E)))
        if not valid(solution, forbidden(n, clauses)):
            raise ArithmeticError("bad signed lift")
    return n, clauses, blocks, extend, solution
