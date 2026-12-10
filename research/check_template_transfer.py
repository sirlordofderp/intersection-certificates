"""Finite controls for the fixed-order transfer proof; no SDP solver required."""
from collections import Counter
from itertools import combinations
import json

from path_orientation import fixed_host, path_triples
from template_transfer import wire_template


def check(ok):
    if not ok:
        raise AssertionError("template transfer regression")


def axis_tables(n):
    full = (1 << (1 << n)) - 1
    axes = []
    for i in range(n):
        width = 1 << (i+1)
        axis = ((1 << (width//2))-1) << (width//2)
        while width < 1 << n:
            axis |= axis << width
            width *= 2
        axes.append(axis)
    return full,axes


def template_test():
    host = fixed_host()
    triples = path_triples(host)
    full,axes = axis_tables(len(host))
    masks = []
    for row in triples:
        a,b,c = [axes[abs(i)-1] ^ (full if i<0 else 0) for i in row]
        masks.append((a^b) | (a^c))
    def models(subset):
        result = full
        for i in subset:
            result &= masks[i]
        return result
    minimal = list(range(len(triples)))
    check(not models(minimal))
    for i in minimal.copy():
        trial = [j for j in minimal if j != i]
        if not models(trial):
            minimal = trial
    check(all(models(j for j in minimal if j != i) for i in minimal))
    flip = {abs(i) for i in triples[minimal[0]] if i<0}
    def switched(row):
        return tuple(-i if abs(i) in flip else i for i in row)
    deleted = switched(triples[minimal[0]])
    rest = [switched(triples[j]) for j in minimal[1:]]
    allowable = models(minimal[1:])
    for pattern in range(8):
        pin = full
        for k,lit in enumerate(triples[minimal[0]]):
            word = axes[abs(lit)-1]
            pin &= word if bool(pattern >> k & 1)==(lit>0) else full^word
        check(bool(pin & allowable) == (pattern in (0,7)))
    source = list(combinations(range(1,6),3))
    labels,compiled = wire_template(5,source,len(host),deleted,rest)
    types = set(rest+[deleted])
    check(all(tuple(labels[abs(i)-1]*(1 if i>0 else -1) for i in row) in types for row in compiled))
    # An equality between each declared port and its source bit reduces extension
    # to the source NAE test independently on every one of 32 source assignments.
    for x in range(32):
        seen = [len({(x>>(i-1)) & 1 for i in row}) > 1 for row in source]
        check(not all(seen))
    return dict(path_triples=len(triples),minimal_size=len(minimal),port_patterns=2,
                wired_variables=len(labels),wired_triples=len(compiled))


def defect_test():
    # Independent enumeration on K6 checks that changing the defective vertex
    # outside an observed star and one additional edge leaves its distribution fixed.
    n = 6
    edges = list(combinations(range(n),2))
    labels = [(1 << u) | (1 << v) for u,v in edges]
    classes = [[] for _ in range(1 << n)]
    syndromes = [0]
    for label in labels:
        syndromes += [s^label for s in syndromes]
    for x,s in enumerate(syndromes):
        classes[s].append(x)
    comparisons = 0
    for v in range(n):
        star = sum(1<<j for j,e in enumerate(edges) if v in e)
        for j,e in enumerate(edges):
            if v in e:
                continue
            scope = star | (1 << j)
            reference = None
            for root in range(n):
                if root == v:
                    continue
                law = Counter(x & scope for x in classes[1^(1<<root)])
                check(all((x & star).bit_count()%2 == (v==0) for x in law))
                if reference is not None:
                    check(law == reference)
                    comparisons += 1
                reference = law
    return comparisons


if __name__=="__main__":
    print(json.dumps(dict(template=template_test(),equal_defect_distributions=defect_test()),indent=2))
