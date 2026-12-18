"""Independent finite checks for SAT-Omega C76/G3 and C79/G1. Standard library."""
import json
from itertools import product


def project(rows, n):
    # Each mask encodes a parity equation. Bit n is the right-hand side.
    saved = []
    for i in range(n):
        pivot = next((row for row in rows if row >> i & 1), 0)
        saved.append(pivot)
        rows = [row ^ pivot if row >> i & 1 else row for row in rows]
    if any(rows):
        return None
    word = 1 << n
    for i in reversed(range(n)):
        word |= ((saved[i] & word).bit_count() % 2) << i
    return word ^ (1 << n)


def systems():
    n = 3
    yes = no = 0
    for rows in product(range(1 << (n + 1)), repeat=4):
        solutions = [x for x in range(1 << n)
                     if all((x & r).bit_count() % 2 == r >> n for r in rows)]
        x = project(rows, n)
        if solutions:
            assert x in solutions
            yes += 1
        else:
            assert x is None
            no += 1
    return dict(feasible=yes, infeasible=no)


def plane():
    full = frozenset(range(4))
    sets = [frozenset(x for x in full if mask >> x & 1) for mask in range(16)]

    def hull(points):
        return frozenset(a ^ b ^ c for a in points for b in points for c in points)

    def solve(blocks):
        shell = full
        while True:
            nxt = shell.intersection(*(hull(s & shell) for s in blocks))
            if not nxt:
                return 'UNSAT', None
            if nxt == shell:
                break
            assert len(nxt) < len(shell)
            shell = nxt
        if any(not shell <= s for s in blocks):
            return 'OUTSIDE', None
        x = min(shell)
        # Each table entry owns a separate private two-bit witness.
        return 'SAT', (x, [(x + i) % 4 for i in range(4)])

    counts = dict(SAT=0, UNSAT=0, OUTSIDE_yes=0, OUTSIDE_no=0)
    for blocks in product(sets, repeat=4):
        label, data = solve(blocks)
        actual = [x for x in range(4) if all(x in b for b in blocks)]
        if label == 'SAT':
            x, priv = data
            assert x in actual and all((p-i) % 4 == x for i, p in enumerate(priv))
        elif label == 'UNSAT':
            assert not actual
        else:
            label += '_yes' if actual else '_no'
        counts[label] += 1
    punctures = [full - {i} for i in full]
    assert all(hull(s) == full for s in punctures)
    assert solve(punctures)[0] == 'OUTSIDE'
    assert not full.intersection(*punctures)
    assert all(full.intersection(*(s for s in punctures if s != t)) for t in punctures)
    return counts


if __name__ == '__main__':
    print(json.dumps(dict(projection=systems(), charts=plane()), indent=2))
