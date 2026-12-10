"""Compare semantic failure compression with exact signed enumeration."""
import json
from itertools import combinations, product
from random import Random

from check_tail_cover import matching_encoding
from joint_failures import failure_samples, solve_joint
from local_selector import holds, normalize
from tail_cover import tail_graph


def check(ok):
    if not ok:
        raise AssertionError("joint failure regression")


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = (v & -v).bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def parity_instance(k):
    # Prism on two k-cycles, with a single charged vertex.
    edges = [(s*k+i,s*k+(i+1)%k) for s in (0,1) for i in range(k)]
    edges.extend((i,i+k) for i in range(k))
    clauses = []
    for v in range(2*k):
        incident = [i+1 for i,edge in enumerate(edges) if v in edge]
        for bits in product(range(2),repeat=3):
            if sum(bits)%2 != (v==0):
                clauses.append(tuple(-i if b else i for i,b in zip(incident,bits)))
    return matching_encoding(clauses)


def main():
    rng = Random(49999)
    decisions = {}
    for _ in range(300):
        n=5
        rows = normalize(n,[tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),rng.randint(1,3)))
                            for _ in range(rng.randint(1,22))])
        base,vertices,adj,_ = tail_graph(n,rows)
        edges = [(vertices[i],vertices[j]) for i,mask in enumerate(adj) for j in range(i) if mask >> j & 1]
        def observation(x):
            return 1 + sum(2 << i for i,(a,b) in enumerate(edges) if not holds([a+b],x))
        universe = [x for x in range(1 << n) if holds(base,x)]
        samples = failure_samples(n,base,edges)
        check(set(samples) <= set(universe))
        check(rank(map(observation,universe)) == rank(map(observation,samples)))
        good = [x for x in range(1 << n) if holds(rows,x)]
        state,model,stats = solve_joint(n,rows)
        decisions[state] = decisions.get(state,0)+1
        if state=="SAT":
            check(model in good)
        if state=="UNSAT":
            check(not good)
        if "certificate" in stats:
            check(all(sum(not holds([edges[i][0]+edges[i][1]],x) for i in stats["certificate"])%2
                      for x in universe))

    parity_runs=[]
    for k in (3,5,8):
        n,encoded = parity_instance(k)
        state,_,stats = solve_joint(n,encoded)
        check(state=="UNSAT" and stats["reason"]=="constant parity")
        parity_runs.append(dict(vertices=2*k,clauses=8*k,samples=stats["samples"],
                                certificate_size=len(stats["certificate"])))
    signs = [tuple(i*s for i,s in zip((1,2,3),sg)) for sg in product((-1,1),repeat=3)]
    matching=[]
    for rows in (signs,signs[:1]+signs[2:]):
        n,encoded = matching_encoding(rows)
        state,model,stats = solve_joint(n,encoded)
        check(state == ("UNSAT" if len(rows)==8 else "SAT"))
        if model is not None:
            check(holds(encoded,model))
        matching.append(dict(status=state,reason=stats["reason"],samples=stats["samples"]))

    threshold = [tuple(s*v for v in triple) for triple in combinations(range(1,6),3) for s in (-1,1)]
    check(not any(holds(threshold,x) for x in range(32)))
    states=[]
    for copies in (1,3):
        rows = [tuple((abs(v)+5*i)*(1 if v>0 else -1) for v in c)
                for i in range(copies) for c in threshold]
        n,encoded = matching_encoding(rows)
        state,_,stats = solve_joint(n,encoded)
        check(state=="OUTSIDE" and stats["reason"]=="rank cap")
        states.append(dict(copies=copies,rank=stats["rank"],samples=stats["samples"]))
    print(json.dumps(dict(exhaustive_signed=decisions,prisms=parity_runs,matching=matching,
                          five_bit_threshold=states),indent=2))


if __name__ == "__main__":
    main()
