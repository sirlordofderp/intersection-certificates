"""Every linear projection of the six-dimensional discrepancy space."""
from itertools import product
import json
from random import Random

from parity_sections import count_slice, solve_occurrences


def cube(r):
    return [tuple((i+1)*s for i, s in enumerate(signs))
            for signs in product((1, -1), repeat=r)]


def spaces(d):
    # Unique reduced echelon form, pivot at lowest set bit.
    if not d:
        yield ()
        return
    for tail in spaces(d-1):
        rows = tuple(v << 1 for v in tail)
        yield rows
        free = ((1 << d)-2) ^ sum(v & -v for v in rows)
        mask = free
        while True:
            yield (1 | mask,) + rows
            if not mask:
                break
            mask = (mask-1) & free


def discrepancies(word, r, m):
    return (word >> r) ^ ((word % (1 << r))*(((1 << (r*(m-1)))-1)//((1 << r)-1)))


def lift_rows(forms, r, target):
    rows = []
    for i, form in enumerate(forms):
        x, a = form, form << r
        while x:
            a ^= x % (1 << r)
            x >>= r
        rows.append((a, (target >> i) & 1))
    return rows


def valid(f, word):
    return all(any((word >> (i*len(c)+j) & 1) == (t > 0) for j, t in enumerate(c))
               for i, c in enumerate(f))


def check(f):
    attained = {discrepancies(w, 2, 4) for w in range(256) if valid(f, w)}
    counts, missing, trials = [0]*7, [0]*7, 0
    for basis in spaces(6):
        k = len(basis)
        counts[k] += 1
        seen = {sum(((v & d).bit_count() % 2) << i for i, v in enumerate(basis)) for d in attained}
        missing[k] += (1 << k)-len(seen)
        if k < 4:
            assert len(seen) == 1 << k
        for target in range(1 << k):
            trials += 1
            # Directly test the recovery algorithm on all failures and a
            # deterministic sample of successes, including all exact syndromes.
            if target in seen and k < 6 and trials % 9:
                continue
            rows = lift_rows(basis, 2, target)
            status, word = count_slice(f, rows)
            assert status == ("SAT" if target in seen else "UNSAT")
            if word is not None:
                assert valid(f, word) and all((word & a).bit_count() % 2 == b for a, b in rows)
    return dict(projections=counts, absent_by_rank=missing, affine_queries=trials,
                zero_attained=0 in attained, total_attained=len(attained))


def main():
    f = cube(2)
    g = f[:-1]+f[:1]
    a, b = check(f), check(g)
    assert not a["zero_attained"] and b["zero_attained"]
    rng = Random(712)
    trials = 0
    for r in (3, 4, 5):
        m = 1 << r
        for f in (cube(r), cube(r)[:-1]+cube(r)[:1]):
            for _ in range(4):
                k = r*m//2-1
                rows = lift_rows([rng.getrandbits(r*(m-1)) for _ in range(k)], r, rng.getrandbits(k))
                status, word = count_slice(f, rows)
                assert status == "SAT" and valid(f, word)
                assert all((word & x).bit_count() % 2 == y for x, y in rows)
                trials += 1
            status, model = solve_occurrences(f)
            assert status == ("SAT" if f[-1] == f[0] else "UNSAT")
    print(json.dumps(dict(satisfiable=b, unsatisfiable=a, wider_slices=trials),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
