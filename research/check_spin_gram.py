"""Independent Boolean, colouring, and exact marginal checks for SPIN-GRAM.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from random import Random

from check_tail_cover import matching_encoding
from local_selector import holds
from path_orientation import expand_edges, fixed_host, path_triples, signed_formula
from spin_gram import solve_spins


def check(ok):
    if not ok:
        raise AssertionError("spin certificate regression")


def local_law(edges):
    # Bipartition only this small support. Spins on edges are signed readouts
    # of independent fair signs attached to vertices on the selected side.
    nbr = {}
    for u,v in edges:
        nbr.setdefault(u,set()).add(v)
        nbr.setdefault(v,set()).add(u)
    side = {}
    for root in sorted(nbr):
        if root in side:
            continue
        side[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v in nbr[u]:
                if v not in side:
                    side[v] = 1-side[u]
                    stack.append(v)
                check(side[v] != side[u])
    counts = Counter()
    for s in (0,1):
        chosen = [u for u in side if side[u]==s]
        for signs in product((-1,1),repeat=len(chosen)):
            eta = dict(zip(chosen,signs))
            state = tuple(-eta[u] if u in eta else eta[v] for u,v in edges)
            counts[state] += Fraction(1,2**(len(chosen)+1))
    return dict(counts)


def marginal_test(host):
    laws = {():{():Fraction(1)}}
    compared = 0
    for size in range(1,5):
        for subset in combinations(host,size):
            law = local_law(subset)
            for i in range(size):
                marg = Counter()
                for state,weight in law.items():
                    marg[state[:i]+state[i+1:]] += weight
                check(dict(marg) == laws[subset[:i]+subset[i+1:]])
                compared += 1
            if size==2:
                (u,v),(a,b) = subset
                twice = int(u==a)+int(v==b)-int(u==b)-int(v==a)
                check(sum(x*y*p for (x,y),p in law.items()) == Fraction(twice,2))
            if size<=3:
                laws[subset] = law
    return compared


def main():
    rng = Random(11717)
    outcomes = Counter()
    for _ in range(500):
        n = rng.randint(2,7)
        rows = [tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(0,3)))
                for _ in range(rng.randint(0,13))]
        if rng.randrange(2):
            planted = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3))
                       for _ in range(4)] if n>=3 else []
            rows.extend(signed_formula(planted))
        state,model,_ = solve_spins(n,rows)
        outcomes[state] += 1
        if state=="SAT":
            check(holds(rows,model))
        if state=="UNSAT":
            check(not any(holds(rows,x) for x in range(1 << n)))

    threshold = [tuple(v*s for v in t) for t in combinations(range(1,6),3) for s in (-1,1)]
    result,_,threshold_info = solve_spins(*matching_encoding(threshold))
    check(result=="UNSAT" and threshold_info["method"]=="strict Gram bound")
    cycles = []
    for n in (5,9,18):
        labels = [i*rng.choice((-1,1)) for i in range(1,n+1)]
        rng.shuffle(labels)
        triples = []
        for i in range(n):
            a,b,c = (labels[(i+j)%n] for j in range(3))
            triples.extend([(a,-b,c),(a,-b,-c)])
        rows = signed_formula(triples)
        state,model,stats = solve_spins(n,rows)
        check(state=="SAT" and holds(rows,model) and stats["nullity"]==1)
        cycles.append(stats)

    vertices = list(range(5))
    pairs = list(combinations(vertices,2))
    colourable = 0
    for mask in range(1 << len(pairs)):
        edges = [e for i,e in enumerate(pairs) if mask>>i & 1]
        clauses = signed_formula(path_triples(edges))
        orientable = any(holds(clauses,x) for x in range(1 << len(edges)))
        proper = any(all(c[a]!=c[b] for a,b in edges) for c in product(range(3),repeat=5))
        check(orientable == proper)
        colourable += proper

    host = fixed_host()
    check(len(host)==20 and not any((i,j) in host and (j,k) in host and (i,k) in host
                                    for i,j,k in combinations(range(11),3)))
    check(not any(all(c[a]!=c[b] for a,b in host) for c in product(range(3),repeat=11)))
    deletion = (0,1,0,1,2,0,1,2,1,2,0)
    check(all(deletion[a]!=deletion[b] for a,b in host if (a,b)!=(5,10)))
    overlaps = marginal_test(host)

    expansions = []
    for source in ([(0,1)], list(combinations(range(4),2))):
        mapping,edges = expand_edges(4,source)
        check(all(tuple(sorted((mapping[u],mapping[v]))) in host for u,v in edges))
        triples = path_triples(edges)
        for triple in triples:
            total = Counter()
            for lit in triple:
                u,v = edges[abs(lit)-1]
                sg = 1 if lit>0 else -1
                total[mapping[v]] += sg
                total[mapping[u]] -= sg
            check(sum(x*x for x in total.values()) == 2)
        expansions.append(dict(edges=len(edges),nae_triples=len(triples)))
    # Both lifts of each host edge are oriented by host label, even when
    # vertex numbering in the bipartite double cover has the opposite order.
    double = [(2*u+s,2*v+1-s) for u,v in host for s in (0,1)]
    double_rows = signed_formula(path_triples(double))
    assignment = sum(1<<i for i,(u,v) in enumerate(double) if u%2==0)
    check(holds(double_rows,assignment))
    host_rows = signed_formula(path_triples(host))
    # The host cannot admit a label-only choice by the colouring equivalence.
    # Verify all its path constraints actually occur after identifying copies.
    collapsed = {tuple((1 if k>0 else -1)*((abs(k)-1)//2+1) for k in row) for row in double_rows}
    check(set(host_rows)<=collapsed)
    print(json.dumps(dict(random_outcomes=dict(outcomes),threshold=threshold_info,cycles=cycles,
                          five_vertex_graphs=1024,colourable=colourable,host_marginal_overlaps=overlaps,
                          expansions=expansions,double_cover_variables=len(double)),indent=2))


if __name__=="__main__":
    main()
