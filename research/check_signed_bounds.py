"""Differential replay for signed CNF compilation, flat budgets, and subsumption."""
from collections import Counter
from itertools import combinations, product
import json
from unittest.mock import patch

import affine_elimination as elim
import quadratic_witness as quadratic
from quadratic_witness import solve_clauses


# Keep literal order. It determines the private prefix-product gates.
MISS = ((7, 1, -4), (1, 2, 7), (4, 6, 5), (-1, 6), (4, 7, 2),
        (1, 3, -2), (5, 4, -2), (-3, 5, 1), (3, -6, -4),
        (2, -3, 7), (6, 2, 7))


def check(ok):
    if not ok:
        raise AssertionError("signed completeness regression")


def holds(clauses, x):
    return all(any(bool(x & (1 << (abs(lit)-1))) == (lit > 0) for lit in c)
               for c in clauses)


def run(n, clauses):
    normalized = [[(1 << (abs(v)-1), int(v > 0)) for v in c] for c in clauses]
    status, x, stats = solve_clauses(n, normalized)
    if status == "SAT":
        check(x is not None and 0 <= x < 1 << n and holds(clauses, x))
    else:
        check(x is None)
    return status, x, stats


def small_formulas():
    reports = []
    for n in range(3):
        clauses = [tuple((i+1)*a for i, a in enumerate(signs) if a)
                   for signs in product((-1, 0, 1), repeat=n)]
        counts = Counter()
        for word in range(1 << len(clauses)):
            cnf = [c for i, c in enumerate(clauses) if word >> i & 1]
            expected = any(holds(cnf, x) for x in range(1 << n))
            status, _, _ = run(n, cnf)
            check(status == ("SAT" if expected else "UNSAT"))
            counts[status] += 1
        reports.append(dict(variables=n, counts=counts))
    return reports


def parity_graphs():
    triangle = [(0, 1), (1, 2), (2, 0)]
    prism = triangle + [(a+3, b+3) for a, b in triangle] + [(i, i+3) for i in range(3)]
    graphs = [triangle, list(combinations(range(4), 2)), prism]
    reports = []
    for edges in graphs:
        vertices = 1 + max(max(e) for e in edges)
        # A connected incidence matrix has even-parity image. Flip one charge.
        even = (1 << (vertices - vertices % 2))-1
        for charge in (even, even ^ 1):
            cnf = []
            for v in range(vertices):
                scope = [i+1 for i, e in enumerate(edges) if v in e]
                for bits in product((0, 1), repeat=len(scope)):
                    if sum(bits) % 2 != (charge >> v & 1):
                        cnf.append(tuple(-i if b else i for i, b in zip(scope, bits)))
            expected = any(holds(cnf, x) for x in range(1 << len(edges)))
            check(expected == (charge.bit_count() % 2 == 0))
            status, x, _ = run(len(edges), cnf)
            check(status == ("SAT" if expected else "UNSAT"))
            reports.append(dict(vertices=vertices, edges=len(edges), clauses=len(cnf),
                                charge=charge, status=status, witness=x))
    return reports


def flat_families():
    # All nonempty affine flats on two bits, including the whole plane.
    flats = [()] + [((v, b),) for v in (1, 2, 3) for b in (0, 1)]
    flats += [((1, x & 1), (2, x >> 1)) for x in range(4)]
    def points(f):
        return {x for x in range(4) if all((x & v).bit_count() % 2 == b for v, b in f)}
    sizes = {f: points(f) for f in flats}
    for mask in range(1 << len(flats)):
        selected = [f for i, f in enumerate(flats) if mask >> i & 1]
        expected = {a for a in selected if not any(sizes[a] < sizes[b] for b in selected)}
        check(elim.maximal_flats(selected) == expected)
    return 1 << len(flats)


def raw_miss():
    models = [x for x in range(128) if holds(MISS, x)]
    def gate_weight(x):
        return x.bit_count() + sum(not holds((c[:2],), x) for c in MISS if len(c) == 3)
    trace = {}
    project = elim.project_bad
    trials = {}
    def traced_project(fs, direction):
        key = id(fs)
        out = project(fs, direction)
        trials.setdefault(key, {})[direction.bit_length()-1] = len(out)
        return out
    def old_exit(fs, n, budget):
        trace.update(compiled_bits=n, budget=budget, live=len(fs),
                     candidates=sorted(trials[id(fs)].items()),
                     maximal=len(elim.maximal_flats(fs)))
        return None
    # This hook is called only at the previous version's unconditional OUTSIDE.
    with (patch.object(elim, "_compact_projection", old_exit),
          patch.object(elim, "_guarded_residual", return_value=("OUTSIDE", None, {})),
          patch.object(elim, "project_bad", traced_project),
          patch.object(quadratic, "solve", quadratic._solve_before_guarded_projection)):
        s, _, old = run(7, MISS)
    check(s == "OUTSIDE" and old["deferred"] == 0 and old["conversion"] == 31)
    old["elimination"].pop("guarded_residual")  # Historical report predates this attempt.
    check(len(trace["candidates"]) == 10 and min(v for _, v in trace["candidates"]) > trace["budget"])
    s, witness, new = run(7, MISS)
    check(s == "SAT" and witness in models and new["elimination"]["compacted"] == 1)
    check(len(models) == 29 and min(map(gate_weight, models)) == 5)
    # For each single clause/literal deletion use the former full solver and
    # compare with a fresh truth-table oracle. This is local minimality only.
    variants = [MISS[:i] + MISS[i+1:] for i in range(len(MISS))]
    variants += [MISS[:i] + (c[:j] + c[j+1:],) + MISS[i+1:]
                 for i, c in enumerate(MISS) for j in range(len(c))]
    counts = Counter()
    with (patch.object(elim, "_compact_projection", return_value=None),
          patch.object(elim, "_guarded_residual", return_value=("OUTSIDE", None, {})),
          patch.object(quadratic, "solve", quadratic._solve_before_guarded_projection)):
        for cnf in variants:
            status, _, _ = run(7, cnf)
            check(status == ("SAT" if any(holds(cnf, x) for x in range(128)) else "UNSAT"))
            counts[status] += 1
    return dict(signed_clauses=MISS, models=len(models), least_compiled_weight=min(map(gate_weight, models)),
                old=old, overflow=trace, repaired_witness=witness, repaired=new,
                single_deletions=counts)


if __name__ == "__main__":
    print(json.dumps(dict(small=small_formulas(), parity_graphs=parity_graphs(),
                          flat_families=flat_families(), regression=raw_miss()), indent=2))
