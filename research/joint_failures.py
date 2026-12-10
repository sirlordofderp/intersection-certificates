"""Exact parity relations between projected failure indicators on a binary background."""
from itertools import product

from local_selector import closure_samples, holds, normalize, two_sat_model
from tail_cover import lift, tail_graph


def failure_samples(n, background, edges):
    # Translation by the baseline can only delete variables from a monomial.
    terms = {0}
    for left,right in edges:
        variables = {abs(k)-1 for k in left+right}
        local = [0]
        for i in variables:
            local += [s | (1 << i) for s in local]
        terms.update(local)
    return sorted(set(closure_samples(n,background,sorted(terms))))


def relation_basis(columns, constant):
    """Return either an XOR-to-one certificate or indices spanning all failures."""
    basis = {}
    independent = []
    def reduce(vector, label):
        while vector:
            lead = vector.bit_length()-1
            if lead not in basis:
                break
            pivot,indices = basis[lead]
            vector ^= pivot
            label ^= indices
        return vector,label
    for i,column in enumerate(columns):
        rest,label = reduce(column,1 << i)
        if rest:
            independent.append(i)
            basis[rest.bit_length()-1] = (rest,label)
    rest,label = reduce(constant,0)
    return independent, None if rest else label


def solve_joint(n, clauses):
    rows = normalize(n,clauses)
    background,vertices,neighbors,tails = tail_graph(n,rows)
    edges = [(vertices[i],vertices[j]) for i,adj in enumerate(neighbors)
             for j in range(i) if adj >> j & 1]
    samples = failure_samples(n,background,edges)
    stats = {"edges":len(edges),"samples":len(samples)}
    if not samples:
        return "UNSAT",None,dict(stats,reason="binary background")
    columns = [0]*len(edges)
    for j,x in enumerate(samples):
        flag = 1 << j
        truth = {v:holds([v],x) for v in vertices}
        good = True
        for i,(a,b) in enumerate(edges):
            if not truth[a] and not truth[b]:
                columns[i] |= flag
                good = False
        if good:
            return "SAT",lift(x,tails,rows),dict(stats,reason="sample")
    independent,parity = relation_basis(columns,(1 << len(samples))-1)
    stats["rank"] = len(independent)
    if parity is not None:
        return "UNSAT",None,dict(stats,reason="constant parity",certificate=[
            i for i in range(len(edges)) if parity >> i & 1])
    if len(independent) > (n+len(rows)+2).bit_length()-1:
        return "OUTSIDE",None,dict(stats,reason="rank cap")
    for chosen in product(*(edges[i] for i in independent)):
        x = two_sat_model(n,background+list(chosen))
        if x is not None:
            return "SAT",lift(x,tails,rows),dict(stats,reason="rank search")
    return "UNSAT",None,dict(stats,reason="rank exhaustion")
