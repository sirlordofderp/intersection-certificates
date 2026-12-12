"""Independent cyclic clause tests and signed end-to-end recovery."""
import json
from random import Random
from cycle_elimination import (encode, residual, signed_cycles, private_word,
                               solve_cycles, compile_cycles)


def truth(n, raw, x):
    # Direct original clauses, independent of the normalization and compiler.
    bits = [(x >> i) % 2 for i in range(n)]
    for i in range(n):
        if bits[i]+2*bits[(i+1) % n] == (raw >> (2*i)) % 4:
            return False
    values = [(raw >> (2*n+i)) % 2 for i in range(n)]
    return bits[0::2] != values[0::2] and bits[1::2] != values[1::2]


def cycles():
    reports = []
    for n in (6, 8):
        count = 0
        for z in range(1 << (2*n)):
            # Exactly one representative per class after complementing variables.
            raw = (z >> n) << (2*n)
            raw |= sum(((z >> i) % 2) << (2*i+1) for i in range(n))
            ans = private_word(n, raw)
            ok = any(truth(n, raw, x) for x in range(1 << n))
            assert ok == bool(residual(n, raw)) == (ans is not None)
            if ok:
                assert truth(n, raw, ans)
            else:
                count += 1
        assert count == 2
        reports.append(dict(n=n, targets=1 << (2*n), unsat=count))
    return reports


def formula_test():
    rng = Random(193)
    sat = exhaustive = 0
    for _ in range(250):
        r = rng.randrange(1, 8)
        names = [7+100*j for j in range(r)]
        index = {j: i for i, j in enumerate(names)}
        f = [[rng.choice(names)*rng.choice((-1, 1)) for _ in range(rng.choice((0, 1, 2, 3, 3, 15)))]
             for _ in range(rng.randrange(11))]
        systems = signed_cycles(names, f)
        flat = compile_cycles(r, systems)
        words = []
        for x in range(1 << r):
            valid = all(any((x >> index[abs(j)]) % 2 == (j > 0) for j in row) for row in f)
            assert valid == all(any((x & a).bit_count() % 2 != b for a, b in rows) for rows in flat)
            if valid:
                words.append(x)
        status, y, private, path = solve_cycles(r, systems)
        exhaustive += path == "enumerate"
        assert (status == "SAT") == bool(words)
        if words:
            sat += 1
            assert y in words
            for (n, base, cols), x in zip(systems, private):
                for i, delta in enumerate(cols):
                    if y >> i & 1:
                        base ^= delta
                assert truth(n, base, x)
    return dict(trials=250, sat=sat, streamed=exhaustive)


def decision_tree():
    # One control per internal tree vertex, shared along descendant paths.
    height = 7
    f = []
    for word in range(1 << height):
        at, row = 1, []
        for j in range(height):
            b = word >> j & 1
            row.append(-at if b else at)
            at = at*2+b
        f.append(row)
    names = list(range(1, 1 << height))
    for sat in (False, True):
        if sat:
            f[-1] = f[0]
        systems = signed_cycles(names, f)
        status, y, words, method = solve_cycles(len(names), systems)
        assert method == "count" and (status == "SAT") == sat
        if sat:
            assert all(any((y >> (abs(j)-1)) % 2 == (j > 0) for j in row) for row in f)
            assert len(words) == len(f)
    return dict(controls=len(names), blocks=len(f), raw_variables=len(names)+6*len(f),
                raw_clauses=8*len(f), checked=["UNSAT", "SAT"], method=method)


if __name__ == "__main__":
    for value in range(2048):
        assert residual(6, encode(6, value)) == value
    print(json.dumps(dict(cycles=cycles(), signed=formula_test(), tree=decision_tree()),
                     sort_keys=True, indent=2))
