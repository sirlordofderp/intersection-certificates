"""Truth-table checks, graph enumeration, and a matching-graph SAT reduction."""
import json
from itertools import combinations, product
from random import Random

from local_selector import holds, normalize, solve_local
from tail_cover import binary_theory, common_binary_closure, maximal_sets, solve_covers, tail_graph


def check(ok):
    if not ok:
        raise AssertionError("tail-cover regression")


def matching_encoding(clauses):
    """Four fresh literal occurrences and a private pivot per source 3-clause."""
    rows = []
    copies = {}
    for j,(a,b,c) in enumerate(clauses):
        pivot = 5*j+5
        tails = []
        for k,lit in enumerate((a,b,c,c),1):
            v = 5*j+k
            copies.setdefault(abs(lit),[]).append(v)
            tails.append(v if lit>0 else -v)
        rows.extend([(pivot,*tails[:2]),(-pivot,*tails[2:])])
    for group in copies.values():
        if len(group)>1:
            rows.extend([(-u,v) for u,v in zip(group,group[1:]+group[:1])])
    return 5*len(clauses),rows


def main():
    pairs = list(combinations(range(5),2))
    for mask in range(1 << len(pairs)):
        adj = [0]*5
        for j,(u,v) in enumerate(pairs):
            if mask >> j & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        valid = {x for x in range(32) if all(not (x >> i & 1 and x & a) for i,a in enumerate(adj))}
        expected = {x for x in valid if all((x | 1 << i) not in valid for i in range(5) if not x >> i & 1)}
        enumerated = list(maximal_sets(adj))
        check(set(enumerated) == expected and len(enumerated) == len(expected))

    rng = Random(32452843)
    totals = {}
    for _ in range(400):
        n = rng.randint(2,6)
        rows = normalize(n,[tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(1,3)))
                            for _ in range(rng.randint(0,18))])
        expected = any(holds(rows,x) for x in range(1 << n))
        binary = [r for r in rows if len(r)<=2]
        models = [x for x in range(1 << n) if holds(binary,x)]
        lits = [v*s for v in range(1,n+1) for s in (-1,1)]
        candidates = [(v,) for v in lits] + [tuple(sorted((v,w))) for v,w in combinations(lits,2)
                                              if v != -w]
        theory = binary_theory(n,binary)
        check(theory == ({r for r in candidates if all(holds([r],x) for x in models)} if models else None))
        state,model,_ = solve_covers(n,rows,limit=10000)
        check(state != "OUTSIDE" and (state == "SAT") == expected)
        if model is not None:
            check(holds(rows,model))
        totals[state] = totals.get(state,0)+1
    for _ in range(40):
        n = 4
        rows = [tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3))
                for _ in range(rng.randint(1,7))]
        size,encoded = matching_encoding(rows)
        _,vertices,adj,_ = tail_graph(size,normalize(size,encoded))
        check(len(vertices) == 2*len(rows) and all(mask.bit_count()==1 for mask in adj))
        expected = any(holds(rows,x) for x in range(1 << n))
        state,model,_ = solve_covers(size,encoded,limit=1 << len(rows))
        check((state == "SAT") == expected and state != "OUTSIDE")
        if model is not None:
            check(holds(encoded,model))

    contradictory = [tuple(v*s for v,s in zip((1,2,3),signs)) for signs in product((-1,1),repeat=3)]
    n,encoded = matching_encoding(contradictory)
    local_state,_,local_stats = solve_local(n,encoded)
    check(local_state == "OUTSIDE" and local_stats["active"] == 34)
    state,_,limit_run = solve_covers(n,encoded)
    check(state == "OUTSIDE" and limit_run["core_size"] >= 3)
    state,_,full = solve_covers(n,encoded,limit=256)
    check(state == "UNSAT" and full["tested"] == 256)
    diamonds = []
    for stages in (3,8,16):
        background = [(1,),(-stages-1,)]
        vertices,neighbors = [],[]
        for i in range(stages):
            p,next_p = i+1,i+2
            u,v = stages+2+2*i,stages+3+2*i
            vertices.extend([(-p,u),(-p,v)])
            neighbors.extend([1 << (2*i+1),1 << (2*i)])
            background.extend([(-u,next_p),(-v,next_p)])
        result,rounds = common_binary_closure(3*stages+1,background,vertices,neighbors)
        check(result is None and rounds == 1)
        diamonds.append(dict(stages=stages,minimal_conflicts=2**stages,rounds=rounds))
    fixture = [(7,1,-4),(1,2,7),(4,6,5),(-1,6),(4,7,2),(1,3,-2),
               (5,4,-2),(-3,5,1),(3,-6,-4),(2,-3,7),(6,2,7)]
    state,model,fixture_stats = solve_covers(7,fixture)
    check(state == "SAT" and holds(fixture,model))
    edges = list(combinations(range(4),2))
    parity_checks = 0
    for charge in range(16):
        residuals = []
        for x in range(64):
            syndrome = 0
            for j,(a,b) in enumerate(edges):
                if x >> j & 1:
                    syndrome ^= (1 << a) | (1 << b)
            residuals.append(syndrome ^ charge)
        check((0 in residuals) == (charge.bit_count()%2 == 0))
        for omitted in range(4):
            models = [x for x,res in enumerate(residuals) if not res & ~(1 << omitted)]
            for i,j in combinations(range(6),2):
                check({(x>>i&1,x>>j&1) for x in models} == set(product(range(2),repeat=2)))
                parity_checks += 1
    print(json.dumps(dict(five_vertex_graphs=1024,signed_truth_tables=totals,matching_reductions=40,
                          matching_limit=limit_run,matching_exhausted=full,diamonds=diamonds,
                          matching_local_decoder=dict(status=local_state,**local_stats),
                          parity_pair_projections=parity_checks,
                          seven_variable_fixture=dict(status=state,model=model,**fixture_stats)),indent=2))


if __name__ == "__main__":
    main()
