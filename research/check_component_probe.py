"""Exhaustive witness-basis and selector-projection checks for affine probes."""
from collections import Counter
from itertools import product
import json
from random import Random

from rainbow_probe import scc_basis, two_context_points
from selector_probe import (choice_path_probe, component_basis, geodesic_probe, horn_basis, oracle_basis,
                            probe_model, project, selector_matrix, solve)


def require(ok, **case):
    if not ok:
        raise AssertionError(case)


def models(rows):
    return [x for x in range(1 << len(rows))
            if all(not ((row & x).bit_count() & 1)
                   for i, row in enumerate(rows) if x >> i & 1)]


def linear_span(points):
    span = {0}
    for point in points:
        if point not in span:
            span.update([point ^ y for y in span])
    return span


def reciprocal_components(rows):
    n = len(rows)
    # Transitive closure and mutual reachability are an independent SCC oracle.
    reach = [row | (1 << i) for i, row in enumerate(rows)]
    for k in range(n):
        for i in range(n):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    return all(not ((reach[i] >> j) & (reach[j] >> i) & 1)
               or (rows[i] >> j & 1) == (rows[j] >> i & 1)
               for i in range(n) for j in range(i))


def check_hull(rows):
    basis = component_basis(rows)
    recognized = reciprocal_components(rows)
    require((basis is not None) == recognized, rows=rows, issue="recognition")
    if not recognized:
        return None
    actual = models(rows)
    span = linear_span(basis)
    require(all(x in actual for x in basis), rows=rows, issue="infeasible witness", basis=basis)
    require(len(span) == 1 << len(basis), rows=rows, issue="basis dependence")
    require(all(x in span for x in actual), rows=rows, issue="incomplete span")
    return len(basis)


def check_matrices():
    dimensions = Counter()
    total = changing = 0
    for rows in product(range(16), repeat=4):
        dim = check_hull(rows)
        if dim is not None:
            dimensions[str(dim)] += 1
        basis, work = scc_basis([(a,) for a in rows])
        actual = models(rows)
        span = linear_span(actual)
        require(all(x in actual for x in basis) and len(span) == 1 << len(basis)
                and linear_span(basis) == span, rows=rows, issue="all directed matrices")
        require(work["contexts"] == work["components"] + work["varying_blocks"],
                rows=rows, issue="directed matrix contexts")
        changing += work["varying_blocks"] > 0
        total += 1
    rng = Random(779041)
    instances = 0
    for sizes in ((2, 3), (1, 2, 2), (3, 3, 2), (2, 2, 2, 2), (3, 2, 3, 3)):
        n = sum(sizes)
        for trial in range(64):
            rows = [0] * n
            start = 0
            for size in sizes:
                stop = start + size
                for i in range(start, stop):
                    if trial % 3 == 0 or (trial % 3 == 1 and rng.randrange(2)):
                        rows[i] |= 1 << i
                    for j in range(start, i):
                        if j + 1 == i or rng.randrange(2):
                            rows[i] |= 1 << j
                            rows[j] |= 1 << i
                    for j in range(stop, n):
                        if rng.randrange(4) == 0:
                            rows[i] |= 1 << j
                start = stop
            order = list(range(n))
            rng.shuffle(order)
            shuffled = [sum(((rows[u] >> v) & 1) << j for j, v in enumerate(order)) for u in order]
            require(check_hull(shuffled) is not None, rows=shuffled)
            instances += 1
    require(check_hull([]) == 0, issue="empty matrix")
    return dict(order_four=total, full_directed_hulls=total, matrices_with_changing_block=changing,
                accepted=sum(dimensions.values()),
                accepted_by_basis_dimension=dict(sorted(dimensions.items())), larger_dags=instances)


def check_selectors():
    rng = Random(3427781)
    instances = [
        [], [[]], [[0]], [[1]], [[0, 0]], [[1, 1]],
        [[1], [], [0, 2, 4]], [[1, 2, 3], [2, 1]],
        [[3], [6], [5]], [[2, 2], [1, 1]],
    ]
    for n in range(1, 5):
        for _ in range(32):
            options = [[rng.randrange(1 << n) for _ in range(rng.randrange(4))]
                       for _ in range(n)]
            instances.append(options)
    scanned = known_models = projected_models = 0
    for options in instances:
        rows, groups = selector_matrix(options)
        require(len(groups) == len(options), options=options, groups=groups)
        actual = {x for x in range(1 << len(options))
                  if all(not (x >> i & 1) or any((a & x).bit_count() % 2 == 0 for a in c)
                         for i, c in enumerate(options))}
        got = {project(y, groups) for y in models(rows)}
        require(actual == got, options=options, expected=actual, projected=got)
        basis = component_basis(rows)
        if basis is not None:
            output = [project(y, groups) for y in basis]
            require(all(x in actual for x in output) and linear_span(output) == linear_span(actual),
                    options=options, issue="projected witness span")
        scanned += 1 << len(rows)
        known_models += len(actual)
        projected_models += len(got)
    return dict(systems=len(instances), selector_assignments=scanned,
                original_model_count=known_models, projected_model_count=projected_models)


def option_models(options):
    return {x for x in range(1 << len(options))
            if all(not (x >> i & 1) or any((a & x).bit_count() % 2 == 0 for a in group)
                   for i, group in enumerate(options))}


def check_two_contexts():
    counts = Counter()

    def check(options, toggles):
        n = len(options)
        other = [[a ^ (int(t) << i) for a, t in zip(group, toggles[i])]
                 for i, group in enumerate(options)]
        first_models, second_models = option_models(options), option_models(other)
        # Close marked vertices under predecessors without using production BFS.
        reachable = sum(1 << i for i, group in enumerate(toggles) if any(group))
        while True:
            bigger = reachable
            for i, group in enumerate(options):
                if any(a & reachable for a in group):
                    bigger |= 1 << i
            if bigger == reachable:
                break
            reachable = bigger
        witnesses = list(two_context_points(options, toggles))
        span = linear_span(x for x, _ in witnesses)
        require(len(witnesses) == reachable.bit_count() and all(
                (x in (second_models if second else first_models)) and x & ~reachable == 0
                for x, second in witnesses), options=options, toggles=toggles, issue="actual contexts")
        require(len(span) == 1 << reachable.bit_count(), options=options, issue="reachable span")
        outside = ((1 << n) - 1) ^ reachable
        quotient = linear_span(x for x in first_models if x & reachable == 0)
        full = linear_span(first_models | second_models)
        require(full == {x for x in range(1 << n) if x & outside in quotient},
                options=options, toggles=toggles, issue="two-fiber exact hull")
        counts[n] += 1

    # Every pair of distinct-mask option families and every possible change
    # of their active parities in dimension two.
    groups = []
    for states in product(range(3), repeat=4):
        groups.append(([a for a, s in enumerate(states) if s],
                       [s - 1 for s in states if s]))
    for (a, t), (b, u) in product(groups, repeat=2):
        check([a, b], [t, u])
    rng = Random(300684)
    for n in range(3, 9):
        for _ in range(40):
            opts = [[rng.randrange(1 << n) for _ in range(rng.randrange(5))] for _ in range(n)]
            check(opts, [[rng.randrange(2) for _ in group] for group in opts])
    return dict(sorted(counts.items()))


def shortest_supports(arcs, probe):
    # Exhaust every simple path, then retain minimum length separately for
    # each endpoint. Used only at small orders by the independent oracle.
    paths = [set() for _ in arcs]
    queue = [(v, 1 << v) for v in range(len(arcs)) if probe >> v & 1]
    while queue:
        v, support = queue.pop()
        paths[v].add(support)
        for u in range(len(arcs)):
            if arcs[v] & ~support & (1 << u):
                queue.append((u, support | (1 << u)))
    allowed = set()
    for group in paths:
        shortest = min((x.bit_count() for x in group), default=0)
        allowed.update(x for x in group if x.bit_count() == shortest)
    return allowed


def check_geodesics():
    checked = forest_hits = extra_hits = missed_odd = 0
    for n in range(5):
        possible_rows = [[a for a in range(1 << n) if not (a >> i & 1)] for i in range(n)]
        for arcs in product(*possible_rows):
            paths = [shortest_supports(arcs, p) for p in range(1 << n)]
            for diagonal in range(1 << n):
                rows = [a | (diagonal & (1 << i)) for i, a in enumerate(arcs)]
                options = [(a,) for a in rows]
                actual = set(models(rows))
                for probe, allowed in enumerate(paths):
                    expected = actual & allowed
                    point = geodesic_probe(options, probe)
                    require((point in expected if expected else point is None),
                            rows=rows, probe=probe, point=point, expected=expected)
                    if choice_path_probe(options, probe)[0] is not None:
                        forest_hits += 1
                    elif point is not None:
                        extra_hits += 1
                    elif any((x & probe).bit_count() % 2 for x in actual):
                        missed_odd += 1
                    checked += 1
    rng = Random(524710)
    multis = 0
    for n in range(1, 8):
        for _ in range(32):
            choices = [[rng.randrange(1 << n) for _ in range(rng.randrange(1, 4))] for _ in range(n)]
            arcs = [sum(1 << v for v in range(n) if any(a >> v & 1 for a in group))
                    for group in choices]
            actual = option_models(choices)
            probe = rng.randrange(1 << n)
            expected = shortest_supports(arcs, probe) & actual
            point = geodesic_probe(choices, probe)
            require((point in expected if expected else point is None),
                    options=choices, probe=probe, point=point)
            multis += 1
    # Two vertices per layer provide exponentially many shortest paths.
    # Every active vertex needs an active successor but the last row forbids it.
    depth = 32
    layers = [[0], *[[2 * i + 1, 2 * i + 2] for i in range(depth)], [2 * depth + 1]]
    rows = []
    for i, layer in enumerate(layers):
        outgoing = sum(1 << v for v in layers[i + 1]) if i + 1 < len(layers) else 0
        rows.extend([(outgoing | (1 << v),) for v in layer])
    require(geodesic_probe(rows, 1) is None, issue="layered graph exceptional labeling")
    return dict(matrix_probe_pairs=checked, one_forest_hits=forest_hits,
                additional_shortest_path_hits=extra_hits, remaining_positive_pairs=missed_odd,
                multichoice_truth_tables=multis, layered_dag_shortest_paths=1 << depth)


def check_compression():
    rng = Random(89342)
    systems = [[]]
    systems.extend([(a,) for a in rows] for rows in product(range(8), repeat=3))
    for n in range(1, 9):
        for _ in range(32):
            systems.append([tuple(rng.randrange(1 << n) for _ in range(rng.randrange(4)))
                            for _ in range(n)])
    oracle_calls = queries = varying = 0
    for options in systems:
        n = len(options)
        actual = option_models(options)
        span = linear_span(actual)
        basis, work = scc_basis(options)
        require(set(basis) <= actual and len(span) == 1 << len(basis)
                and linear_span(basis) == span, options=options, issue="general SCC basis")
        varying += work["varying_blocks"]
        require(work["contexts"] == work["components"] + work["varying_blocks"],
                options=options, issue="context counts", work=work)
        calls = 0

        def oracle(restricted, probe):
            nonlocal calls
            calls += 1
            # Each modification is a forced zero. Evaluate the original
            # truth table directly, independently of the solver.
            forbidden = sum(1 << i for i in range(n) if not restricted[i])
            require(all(not group or tuple(group) == tuple(options[i])
                        for i, group in enumerate(restricted)), restricted=restricted)
            return any(not (x & forbidden) and (x & probe).bit_count() % 2 for x in actual)

        recovered = oracle_basis(options, oracle)
        require(set(recovered) <= actual and linear_span(recovered) == span
                and len(recovered) == len(basis), options=options, issue="decision oracle extraction")
        require(calls <= n * (2 * n + 1), calls=calls, n=n)
        oracle_calls += calls
        probes = range(1 << n) if n <= 4 else [0, (1 << n) - 1, rng.randrange(1 << n)]
        for a in probes:
            point = probe_model(options, [a])
            exists = any((a & x).bit_count() % 2 for x in actual)
            require((point is not None) == exists, options=options, probe=a, point=point)
            if exists:
                require(point in actual and (a & point).bit_count() % 2, probe=a, point=point)
            queries += 1
    # A long asymmetric cycle with one free external bit. Both diagonal
    # contexts together span the whole block, without scanning its truth table.
    cycle = 80
    rows = [(1 << i) | (1 << ((i + 1) % cycle)) for i in range(cycle)]
    rows[0] |= 1 << cycle
    options = [(a,) for a in rows] + [(0,)]
    basis, work = scc_basis(options)
    require(len(basis) == cycle + 1 and work["varying_blocks"] == 1 and work["enumerated"] == 2,
            length=len(basis), work=work)
    # Independent elimination on the large instance without expanding its span.
    pivots = {}
    for x in basis:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        require(x != 0, issue="large cycle dependence")
        pivots[x.bit_length()] = x
    # Each option of the central row reaches exactly one leaf; no fixed
    # choice of a single option per row makes the whole star strongly connected.
    star = 73
    options = [[1 | (1 << j) | ((1 << star) if j == 1 else 0) for j in range(1, star)]]
    options += [[1 | (1 << j)] for j in range(1, star)] + [[0]]
    star_basis, star_work = scc_basis(options)
    require(len(star_basis) == star + 1 and star_work["varying_blocks"] == 1
            and star_work["enumerated"] == 2, issue="union graph star", work=star_work)
    return dict(systems=len(systems), probes=queries, decision_oracle_calls=oracle_calls,
                varying_blocks_in_small_systems=varying, large_directed_cycle=dict(
                    vertices=cycle, rank=len(basis), enumerated_points=work["enumerated"]),
                multichoice_star=dict(vertices=star, center_options=star - 1, rank=len(star_basis),
                                      enumerated_points=star_work["enumerated"]))


def check_horn():
    def check(options):
        n = len(options)
        models = option_models(options)
        expected = set()
        for i in range(n):
            containing = [x for x in models if x >> i & 1]
            if containing:
                point = (1 << n) - 1
                for x in containing:
                    point &= x
                expected.add(point)
        actual = horn_basis(options)
        require(actual is not None and set(actual) == expected and expected <= models,
                options=options, issue="least models")
        span = linear_span(actual)
        require(span == linear_span(models) and len(span) == 1 << len(actual), options=options)

    exhaustive = 0
    for n in range(4):
        groups = []
        for i in range(n):
            variables = [j for j in range(n) if j != i]
            choices = [[0]]
            for labels in product(range(3), repeat=len(variables)):
                if labels.count(2) <= 1:
                    choices.append([(1 << j) | ((1 << i) if t == 2 else 0)
                                    for j, t in zip(variables, labels) if t])
            groups.append(choices)
        for options in product(*groups):
            check(options)
            exhaustive += 1
    cycles = 0
    for n in range(3, 9):
        for d in range(1 << n):
            check([[(1 << ((i + 1) % n)) | (d & (1 << i))] for i in range(n)])
            cycles += 1
    n = 96
    rows = [[(1 << i) | (1 << ((i + 1) % n))] for i in range(n)]
    points, work = scc_basis(rows, horn_basis)
    require(points == [(1 << n) - 1] and work["enumerated"] == 0 and work["specialized"] == 1,
            issue="fixed directed cycle")
    require(horn_basis([[3, 5], [], []]) is None, issue="two positive alternatives")
    require(horn_basis([[6], [], []]) is None, issue="multivariate literal")
    return dict(exhaustive_through_order_three=exhaustive, signed_cycles=cycles,
                large_fixed_cycle=dict(order=n, rank=len(points), enumerated_points=work["enumerated"]))


def shortfall(clauses):
    # Rado's deficiency formula with all color subsets and explicit spans.
    missing = 0
    for colors in range(1 << len(clauses)):
        normals = (a for i, group in enumerate(clauses) if colors >> i & 1 for a, _ in group)
        rank = len(linear_span(normals)).bit_length() - 1
        missing = max(missing, colors.bit_count() - rank)
    return missing


def check_signed():
    rng = Random(735103)
    outcomes = Counter()

    def check(n, clauses):
        def holds(x):
            return all(any((a & x).bit_count() % 2 == b for a, b in group) for group in clauses)
        status, x = solve(n, clauses)
        expected = ("OUTSIDE_PROMISE" if shortfall(clauses) > 1 else
                    "SAT" if any(holds(x) for x in range(1 << n)) else "UNSAT")
        require(status == expected and ((x is not None and 0 <= x < 1 << n and holds(x))
                                        if status == "SAT" else x is None), clauses=clauses, status=status)
        outcomes[status] += 1

    for n in range(2):
        forms = list(product(range(1 << n), range(2)))
        all_clauses = [tuple(f for i, f in enumerate(forms) if mask >> i & 1)
                       for mask in range(1 << len(forms))]
        for count in range(4):
            for clauses in product(all_clauses, repeat=count):
                check(n, clauses)
    for _ in range(360):
        n = rng.randrange(1, 8)
        clauses = [[(rng.randrange(1 << n), rng.randrange(2)) for _ in range(rng.randrange(6))]
                   for _ in range(rng.randrange(9))]
        check(n, clauses)
    # Dense signed systems with a designated independent pivot per row.
    # Shuffle variables, clauses, options and occasionally add an independent
    # outside-core obligation so the witness lift is exercised.
    for _ in range(300):
        r = rng.randrange(1, 7)
        permutation = list(range(r))
        rng.shuffle(permutation)
        clauses = [[(1 << i, rng.randrange(2))] +
                   [(rng.randrange(1 << r), rng.randrange(2)) for _ in range(rng.randrange(4))]
                   for i in permutation]
        clauses.append([(rng.randrange(1 << r), rng.randrange(2)) for _ in range(rng.randrange(4))])
        if rng.randrange(2):
            clauses.append([(rng.randrange(1 << r) | (1 << r), rng.randrange(2))])
        for group in clauses:
            rng.shuffle(group)
        rng.shuffle(clauses)
        check(r + 1, clauses)
    return dict(sorted(outcomes.items()))


def main():
    print(json.dumps(dict(component_hulls=check_matrices(), selector_lifts=check_selectors(),
                          varying_option_fibers=check_two_contexts(), geodesics=check_geodesics(),
                          compression=check_compression(), fixed_horn=check_horn(),
                          signed_solver=check_signed()), indent=2))


if __name__ == "__main__":
    main()
