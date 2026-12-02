"""Replay the directed path and two-diagonal span tests against truth tables."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from random import Random

from rainbow_probe import two_context_points
from selector_probe import choice_path_probe, choice_uniform_probe_family, path_probe, uniform_probe_family


def require(condition, **case):
    if not condition:
        raise AssertionError(case)


def reachable(rows, initial):
    result = initial
    while True:
        more = result
        for i, row in enumerate(rows):
            if (result >> i) & 1:
                more |= row
        if more == result:
            return result
        result = more


def models(rows):
    return frozenset(x for x in range(1 << len(rows))
                     if all(not ((x >> i) & 1) or (x & row).bit_count() % 2 == 0
                            for i, row in enumerate(rows)))


@lru_cache(maxsize=2048)
def span(points):
    result = {0}
    for v in points:
        if v not in result:
            result.update([v ^ u for u in result])
    return frozenset(result)


def label(rows, diagonal):
    return tuple(row | (diagonal & (1 << i)) for i, row in enumerate(rows))


def check_witnesses(witnesses, reached, model_sets):
    require(len(witnesses) == reached.bit_count(),
            issue="witness count", reached=reached, witnesses=witnesses)
    points = frozenset(point for point, context in witnesses)
    require(all(point in model_sets[context] and point & ~reached == 0
                for point, context in witnesses),
            issue="witness feasibility", witnesses=witnesses)
    require(len(span(points)) == 1 << reached.bit_count(),
            issue="witness independence", reached=reached, witnesses=witnesses)


def exhaustive():
    totals = Counter()
    for n in range(5):
        diagonals = range(1 << n)
        full = (1 << n) - 1
        row_choices = [[row for row in diagonals if not ((row >> i) & 1)] for i in range(n)]
        for off in product(*row_choices):
            reaches = [reachable(off, a) for a in diagonals]
            strong = n > 0 and all(reaches[1 << i] == full for i in range(n))
            actual = [models(label(off, d)) for d in diagonals]
            hulls = [span(points) for points in actual]
            uniform = set()
            for a in diagonals:
                possible_diagonals = set()
                exceptional_count = 0
                candidate_diagonals = set()
                for d in diagonals:
                    witness, reached, candidate = path_probe(label(off, d), a)
                    odd = any((x & a).bit_count() % 2 for x in actual[d])
                    require(reached == reaches[a] and not (candidate & ~reached),
                            issue="reachability", off=off, diagonal=d, probe=a)
                    candidate_diagonals.add(candidate)
                    agrees = d & reached == candidate
                    require(agrees == (witness is None),
                            issue="candidate check", off=off, diagonal=d, probe=a)
                    if witness is not None:
                        require(witness in actual[d] and (witness & a).bit_count() % 2,
                                issue="odd witness", off=off, diagonal=d, probe=a)
                        totals["path_hits"] += 1
                    elif odd:
                        totals["candidate_but_odd"] += 1
                    else:
                        possible_diagonals.add(d & reached)
                        exceptional_count += 1
                        totals["candidate_and_invariant"] += 1
                    totals["matrix_probe_pairs"] += 1
                require(len(candidate_diagonals) == 1 and possible_diagonals <= candidate_diagonals,
                        issue="unique reachable pattern", off=off, probe=a)
                require(exceptional_count in (0, 1 << (n - reaches[a].bit_count())),
                        issue="invariant cylinder size", off=off, probe=a)
                if not exceptional_count:
                    uniform.add(a)
            family = uniform_probe_family(off)
            require((family is not None) == bool(uniform), issue="uniform probe classification", off=off)
            if family is not None:
                a, supports = family
                require(a in uniform and len(supports) <= n+1 and all((x & a).bit_count() % 2 for x in supports),
                        issue="uniform probe list", off=off, probe=a, supports=supports)
                require(all(any(x in points for x in supports) for points in actual), issue="uniform coverage", off=off)
                totals["graphs_with_uniform_list"] += 1
                totals["uniform_list_diagonals"] += 1 << n
            else:
                # Independently test the constructive labeling from the converse.
                reciprocal = sum(1 << i for i in range(n)
                                 if any((off[i] >> j) & (off[j] >> i) & 1 for j in range(n)))
                for a in diagonals:
                    d = (a & reciprocal) | (full ^ reciprocal)
                    require(all((x & a).bit_count() % 2 == 0 for x in actual[d]),
                            issue="invariant labeling", off=off, probe=a, diagonal=d)
                totals["graphs_without_uniform_list"] += 1
                totals["constructed_invariant_labelings"] += 1 << n
            if strong:
                totals["strongly_connected_graphs"] += 1
                used = sum((1 << n) // len(hull) - 1 for hull in hulls)
                require(used <= full, issue="annihilator packing", off=off, used=used)
                reciprocal = all((off[i] >> j & 1) == (off[j] >> i & 1)
                                 for i in range(n) for j in range(i))
                require((used == full) == reciprocal, issue="sharp packing", off=off, used=used)
                totals["strong_packing_equalities"] += int(used == full)
            for d, e in combinations(diagonals, 2):
                changed = d ^ e
                reached = sum(1 << i for i in range(n) if reaches[1 << i] & changed)
                ws = list(two_context_points([(row,) for row in label(off, d)],
                                             [((changed >> i) & 1,) for i in range(n)]))
                check_witnesses(ws, reached, (actual[d], actual[e]))
                remaining_models = frozenset(x for x in actual[d] if not (x & reached))
                remaining_hull = span(remaining_models)
                predicted = {x for x in diagonals if x & ~reached in remaining_hull}
                observed = span(hulls[d] | hulls[e])
                require(observed == predicted, issue="two-context span",
                        off=off, first=d, second=e)
                totals["diagonal_pairs"] += 1
                totals["two_context_witnesses"] += len(ws)
                if strong:
                    totals["strongly_connected_pairs"] += 1
    return dict(sorted(totals.items()))


def larger():
    rng = Random(4344007)
    cases = constructed = 0
    for n in (5, 7, 9):
        for trial in range(40):
            off = tuple(rng.randrange(1 << n) & ~(1 << i) for i in range(n))
            d, e = rng.randrange(1 << n), rng.randrange(1 << n)
            if trial == 0:
                e = d
            first, second = label(off, d), label(off, e)
            reached = sum(1 << i for i in range(n) if reachable(off, 1 << i) & (d ^ e))
            actual = models(first), models(second)
            ws = list(two_context_points([(row,) for row in first],
                                         [(((d ^ e) >> i) & 1,) for i in range(n)]))
            check_witnesses(ws, reached, actual)
            rest = span(frozenset(x for x in actual[0] if not (x & reached)))
            predicted = {x for x in range(1 << n) if x & ~reached in rest}
            require(predicted == span(actual[0] | actual[1]), issue="larger span", rows=first)
            a = rng.randrange(1 << n)
            witness, _, _ = path_probe(first, a)
            if witness is not None:
                require(witness in actual[0] and (witness & a).bit_count() % 2,
                        issue="larger odd witness", rows=first, probe=a)
            constructed += len(ws)
            cases += 1
    return {"cases": cases, "two_context_witnesses": constructed}


def check_choice_rigidity(off, actual):
    n = len(off)
    union = [0] * n
    flat = [(i, row) for i, group in enumerate(off) for row in group]
    for i, row in flat:
        union[i] |= row
    reciprocal = sum(1 << i for i in range(n)
                     if any((union[i] >> j) & (union[j] >> i) & 1 for j in range(n)))
    uniform = {a for a in range(1 << n)
               if all(any((a & x).bit_count() % 2 for x in points) for points in actual)}
    family = choice_uniform_probe_family(off)
    require((family is not None) == bool(uniform), issue="choice rigidity classification", off=off)
    if family is None:
        for a in range(1 << n):
            d = 0
            for p, (i, row) in enumerate(flat):
                complete = (reciprocal >> i) & 1 and row & reciprocal
                label_bit = ((a >> i) & 1) if complete else 1
                d |= label_bit << p
            require(all((a & x).bit_count() % 2 == 0 for x in actual[d]),
                    issue="choice converse labeling", off=off, probe=a, diagonal=d)
    else:
        a, supports = family
        require(a in uniform and len(supports) <= n+1 and all((x & a).bit_count() % 2 for x in supports),
                issue="choice uniform list", off=off, probe=a, supports=supports)
        require(all(any(x in points for x in supports) for points in actual),
                issue="choice uniform coverage", off=off)
    return bool(uniform)


def exhaustive_choice_rigidity():
    row_choices = []
    for i in range(3):
        off_rows = [x for x in range(8) if (x >> i) & 1 == 0]
        row_choices.append([()] + [(row,) for row in off_rows] + list(combinations(off_rows, 2)))
    counts = Counter()
    for off in product(*row_choices):
        flat = [(i, row) for i, group in enumerate(off) for row in group]
        actual = []
        for d in range(1 << len(flat)):
            rows = [[] for _ in off]
            for p, (i, row) in enumerate(flat):
                rows[i].append(row | (((d >> p) & 1) << i))
            actual.append(frozenset(x for x in range(8) if all(not ((x >> i) & 1) or
                                    any((x & row).bit_count() % 2 == 0 for row in group)
                                    for i, group in enumerate(rows))))
        found = check_choice_rigidity(off, actual)
        counts["families"] += 1
        counts["families_with_uniform_list"] += int(found)
        counts["labelings"] += len(actual)
    return dict(sorted(counts.items()))


def cycle_checks():
    cases = disjoint_contexts = 0
    for n in range(3, 10):
        cycle = [1 << ((i + 1) % n) for i in range(n)]
        full = (1 << n) - 1
        a, supports = uniform_probe_family(cycle)
        require(len(supports) == n+1, issue="sharp family", cycle=cycle)
        packed = set()
        for d in range(1 << n):
            rows = label(cycle, d)
            points = models(rows)
            require(any(s in points and (s & a).bit_count() % 2 for s in supports),
                    issue="cycle uniform list", rows=rows)
            zeros = full ^ d
            if zeros.bit_count() <= 1:
                nonempty = points - {0}
                require(bool(nonempty) and nonempty.isdisjoint(packed),
                        issue="sharpness packing", rows=rows)
                packed.update(nonempty)
                disjoint_contexts += 1
            if not zeros:
                predicted = {0, full}
            elif zeros.bit_count() == 1:
                forbidden = cycle[zeros.bit_length() - 1]
                predicted = {x for x in range(1 << n) if not (x & forbidden)}
            else:
                predicted = set(range(1 << n))
            require(span(points) == predicted, issue="cycle hull", rows=rows)
            cases += 1
    return {"orders": list(range(3, 10)), "diagonals": cases, "disjoint_contexts": disjoint_contexts}


def multi_choice():
    """Vary every option label independently, including labels on duplicate arcs."""
    rng = Random(9344187)
    cases = [[], [()], [(0, 0, 0)], [(2, 2), (), (1, 0)], [(2, 4), (4, 1), (1, 2)]]
    for n in range(1, 6):
        for _ in range(10):
            off = [[] for _ in range(n)]
            for _ in range(rng.randrange(2, 7)):
                i = rng.randrange(n)
                off[i].append(rng.randrange(1 << n) & ~(1 << i))
            cases.append(off)

    totals = Counter()
    for off in cases:
        n = len(off)
        flat = [(i, j, row) for i, group in enumerate(off) for j, row in enumerate(group)]
        all_labels = range(1 << len(flat))
        adjacent = [0] * n
        for i, _, row in flat:
            adjacent[i] |= row
        reaches = [reachable(adjacent, a) for a in range(1 << n)]
        systems, actual = [], []
        for d in all_labels:
            rows = [[] for _ in range(n)]
            for p, (i, _, row) in enumerate(flat):
                rows[i].append(row | (((d >> p) & 1) << i))
            systems.append(rows)
            actual.append(frozenset(x for x in range(1 << n)
                                    if all(not ((x >> i) & 1) or
                                           any((x & row).bit_count() % 2 == 0 for row in group)
                                           for i, group in enumerate(rows))))
        check_choice_rigidity(off, actual)
        for a, reached in enumerate(reaches):
            option_mask = sum(1 << p for p, (i, _, _) in enumerate(flat) if (reached >> i) & 1)
            candidates, bad = set(), 0
            for d, rows in enumerate(systems):
                w, reached_by_code, groups = choice_path_probe(rows, a)
                require(reached_by_code == reached, issue="choice reach", rows=rows, probe=a)
                c = sum(((groups[i] >> j) & 1) << p for p, (i, j, _) in enumerate(flat))
                candidates.add(c)
                require((w is None) == (d & option_mask == c),
                        issue="choice candidate", rows=rows, probe=a)
                if w is None:
                    bad += not any((a & x).bit_count() % 2 for x in actual[d])
                else:
                    require(w in actual[d] and (a & w).bit_count() % 2,
                            issue="choice odd witness", rows=rows, probe=a)
                totals["matrix_probe_pairs"] += 1
            require(len(candidates) == 1 and bad in (0, 1 << (len(flat) - option_mask.bit_count())),
                    issue="choice invariant cylinder", off=off, probe=a)

        for d, e in combinations(all_labels, 2):
            changed = 0
            toggles = [[] for _ in range(n)]
            for p, (i, _, _) in enumerate(flat):
                value = ((d ^ e) >> p) & 1
                toggles[i].append(value)
                changed |= value << i
            reached = sum(1 << i for i in range(n) if reaches[1 << i] & changed)
            ws = list(two_context_points(systems[d], toggles))
            check_witnesses(ws, reached, (actual[d], actual[e]))
            rest = span(frozenset(x for x in actual[d] if not (x & reached)))
            predicted = {x for x in range(1 << n) if x & ~reached in rest}
            require(predicted == span(actual[d] | actual[e]), issue="choice union span", rows=systems[d])
            totals["diagonal_pairs"] += 1
            totals["two_context_witnesses"] += len(ws)
    return {"families": len(cases), **dict(sorted(totals.items()))}


if __name__ == "__main__":
    print(json.dumps({"exhaustive_orders_zero_through_four": exhaustive(),
                      "seeded_larger": larger(), "multi_choice": multi_choice(),
                      "order_three_up_to_two_distinct_options": exhaustive_choice_rigidity(),
                      "sharp_cycle_bound_and_hulls": cycle_checks()}, indent=2))
