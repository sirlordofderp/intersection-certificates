"""Independent tiny truth tables and structured families for LOCAL-SELECTORS.md."""
from itertools import combinations, product
import json
from random import Random

from local_selector import holds, normalize, selector_value, solve_local, synthesize, two_sat_model


def check(ok):
    if not ok:
        raise AssertionError("local selector regression")


def regions(n, clauses, pivot, include_ternary):
    scope = [c for c in clauses if include_ternary or len(c) <= 2 or pivot in c or -pivot in c]
    mask = 1 << (pivot-1)
    forced = []
    for x in range(1 << n):
        if x & mask:
            continue
        a = holds(scope, x)
        b = holds(scope, x | mask)
        if a != b:
            forced.append((x, int(b)))
    return forced


def oracle(n, pivot, degree, forced):
    support = [1 << i for i in range(n) if i+1 != pivot]
    terms = [sum(a) for k in range(degree+1) for a in combinations(support,k)]
    vectors = [sum(int(x & term == term) << j for j,(x,_) in enumerate(forced)) for term in terms]
    target = sum(bit << j for j,(_,bit) in enumerate(forced))
    # Exhaust coefficient choices without using Gaussian elimination.
    reachable = {0}
    for column in vectors:
        reachable |= {u ^ column for u in reachable}
    return target in reachable


def main():
    rng = Random(104729)
    counts = {}
    for _ in range(500):
        n = 4
        raw = [tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randrange(1,4)))
               for _ in range(rng.randrange(1,16))]
        clauses = normalize(n,raw)
        binary = [c for c in clauses if len(c) <= 2]
        model = two_sat_model(n,binary)
        check((model is None) == (not any(holds(binary,x) for x in range(1 << n))))
        if model is not None:
            check(holds(binary,model))
        pivot = rng.randint(1,n)
        forced = regions(n,clauses,pivot,False)
        for d in (0,1,2):
            result = synthesize(n,clauses,pivot,d)
            check((result is not None) == oracle(n,pivot,d,forced))
            if result is not None:
                check(all(selector_value(result,x) == b for x,b in forced))
        state,witness,_ = solve_local(n,clauses)
        counts[state] = counts.get(state,0)+1
        if state == "SAT":
            check(holds(clauses,witness))
        if state == "UNSAT":
            check(not any(holds(clauses,x) for x in range(1 << n)))

    for k in range(1,6):
        n = 2*k+1
        axes = [(1,-i) for i in range(2,k+2)] + [(-1,-i) for i in range(k+2,n+1)]
        for d in range(min(k,3)+1):
            check((synthesize(n,axes,1,d) is not None) == (d >= k))
        # A change of coordinates targets the entire relation with only quadratic bits.
        images = set()
        for latent in range(1 << n):
            bit = latent & 1
            left = (latent >> 1) & ((1 << k)-1)
            right = latent >> (k+1)
            images.add(bit + (bit*left << 1) + ((1-bit)*right << (k+1)))
        check(images == {x for x in range(1 << n) if holds(axes,x)})

    # Degree-two separation agrees with guarded satisfiability at the hardness gadget.
    # k=3 forces degree three on an active pair of axes. h=0 keeps both pivots feasible.
    axes = [(1,-i) for i in (2,3,4)] + [(-1,-i) for i in (5,6,7)]
    base = axes + [(8,-i) for i in range(2,8)]
    # All eight polarities of one width-three clause on variables 9,10,11.
    all_clauses = [tuple(sign*v for sign,v in zip(signs,(9,10,11))) for signs in product((-1,1),repeat=3)]
    for removed in (None,0,3,7):
        clauses = list(base)
        for j,(a,b,c) in enumerate(all_clauses):
            if removed == j:
                continue
            aux = 12+j
            clauses.extend([(-8,a,aux),(-aux,b,c)])
        # h=0, zero axes, and all private auxiliaries zero work with either pivot.
        check(holds(clauses,0) and holds(clauses,1))
        if removed is None:
            # The guarded three-variable CNF itself has no model, even with free auxiliaries.
            for w in range(8):
                check(not any(holds(clauses,(1<<7) | w<<8 | gate<<11) for gate in range(256)))
        else:
            # Find one control setting with h=1 and freeze it on both axes.
            control = next((1<<7) | w<<8 | gate<<11 for w in range(8) for gate in range(256)
                           if holds(clauses,(1<<7) | w<<8 | gate<<11))
            forced = [(x,b) for x,b in regions(7,axes,1,True)]
            for x,b in forced:
                check(holds(clauses,control|x|b) and not holds(clauses,control|x|(1-b)))
            check(not oracle(7,1,2,forced))

    # Shuffled signed majority blocks; one external clause ties boundary coordinates together.
    block_cases = []
    for blocks in (3,8,16):
        clauses = []
        n = 4*blocks
        for base in range(0,n,4):
            b = base+1
            for i,j in combinations(range(base+2,base+5),2):
                clauses.extend([(b,-i,-j),(-b,i,j)])
        clauses.append((2,6,10))
        labels = list(range(1,n+1))
        rng.shuffle(labels)
        labels = [v*rng.choice((-1,1)) for v in labels]
        clauses = [tuple(labels[abs(k)-1]*(1 if k>0 else -1) for k in row) for row in clauses]
        rng.shuffle(clauses)
        state,witness,stats = solve_local(n,clauses)
        check(state == "SAT" and holds(clauses,witness))
        check(stats["active"] == 1 and stats["synthesized"] == blocks)
        block_cases.append(stats)

    # A complete control for the three-outcome contract, discovered by the all-signs cube.
    complete = [tuple(sign*v for sign,v in zip(signs,(1,2,3))) for signs in product((-1,1),repeat=3)]
    check(solve_local(3,complete)[0] in ("UNSAT","OUTSIDE"))
    signed_fixture = [(7,1,-4),(1,2,7),(4,6,5),(-1,6),(4,7,2),(1,3,-2),
                      (5,4,-2),(-3,5,1),(3,-6,-4),(2,-3,7),(6,2,7)]
    status, _, stats = solve_local(7,signed_fixture)
    print(json.dumps(dict(random_outcomes=counts, selector_oracle_checks=1500, axes_sizes=5,
                          guarded_controls=4, signed_blocks=block_cases,
                          prior_signed_fixture=dict(status=status,**stats)),indent=2))


if __name__ == "__main__":
    main()
