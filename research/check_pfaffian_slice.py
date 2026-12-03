"""Independent coefficient and truth-table checks for Pfaffian and cubic slices."""
import json
from itertools import combinations, combinations_with_replacement
from random import Random

from check_norm_contraction import disguise, rank
from cubic_slice import cubic_slice, degree_slice
from high_rank_padding import coupled_padding, high_rank_padding, padding_value, tower_mul
from pfaffian_slice import pfaffian_kernel, pfaffian_slice
from quadratic_witness import QuadraticMap, compile_clauses, compose, solve


def check(ok):
    if not ok:
        raise AssertionError("coefficient slice regression")


def reference_pf_rank(F):
    # Direct polarized evaluation on coordinate output characters. Columns
    # use triangular monomials, independently of the production tensor layout.
    def value(a):
        def bit(i,j):
            return (F.pairs.get((i,j),0) & a).bit_count() % 2
        return sum(((bit(i,j)*bit(k,l)) ^ (bit(i,k)*bit(j,l)) ^ (bit(i,l)*bit(j,k))) << r
                   for r,(i,j,k,l) in enumerate(combinations(range(F.n),4)))
    axes = [1 << i for i in range(F.m)]
    singles = {a:value(a) for a in axes}
    return rank(singles[a] if a == b else value(a|b)^singles[a]^singles[b]
                for a,b in combinations_with_replacement(axes,2))


def points(step):
    origin, basis = step
    return set() if origin is None else {origin ^ compose(i,basis) for i in range(1 << len(basis))}


def arbitrary():
    rng = Random(31825)
    hits = [0,0]
    for trial in range(100):
        n = 4 + trial % 4
        m = 1 + trial % 5
        F = QuadraticMap(n,m,rng.getrandbits(m),[rng.getrandbits(m) for _ in range(n)],
                         {p:rng.getrandbits(m) for p in combinations(range(n),2)})
        target = rng.getrandbits(m)
        check(len(pfaffian_kernel(F))+reference_pf_rank(F) == m*(m+1)//2)
        models = {i for i in range(1 << n) if F.value(i) == target}
        for index,method in enumerate((pfaffian_slice,cubic_slice)):
            step = method(F,target)
            if step is not None:
                check(models <= points(step))
                hits[index] += 1
        step = degree_slice(F,target,4)
        if step is not None:
            check(models <= points(step))
    return dict(truth_tables=100, pfaffian_steps=hits[0], cubic_steps=hits[1])


def previous_miss():
    F = QuadraticMap(3,2,3,[1,2,3],{(0,1):1,(1,2):2})
    G,t = coupled_padding(F,F.value(5),half_degree=16)
    H,y,c,shift = disguise(G,t,Random(932),translate_output=False)
    step = pfaffian_slice(H,y)
    check(step is not None and len(step[1]) == 3)
    candidates = points(step)
    models = sorted(z for z in candidates if H.value(z) == y)
    check({compose(z,c)^shift for z in candidates} == set(range(8)))
    check({compose(z,c)^shift for z in models} == {x for x in range(8) if F.value(x)==F.value(5)})
    status, witness, stats = solve(H,y)
    check(status == "SAT" and witness in models and stats["coefficient_steps"] == [("pfaffian",32)])
    return dict(variables=H.n, outputs=H.m, target=y, models=models, witness=witness, removed=32)


def masks():
    reports = []
    for s,shifts,widths in ((4,[1],[3]),(8,[1,3],[7,6])):
        n, t = 3,sum(widths)
        rng = Random(3720+s)
        source = QuadraticMap(n,t,0,[rng.getrandbits(t) for _ in range(n)],
                              {p:rng.getrandbits(t) for p in combinations(range(n),2)})
        def raw(z):
            x = z & 7
            pad = z >> n
            u,v = pad & ((1 << s)-1),pad >> s
            mask, offset = 0,0
            for d,width in zip(shifts,widths):
                power = u
                for _ in range(d):
                    power = tower_mul(s,power,power)
                mask ^= (tower_mul(s,power,v) & ((1 << width)-1)) << offset
                offset += width
            return padding_value(s,0,pad) | ((source.value(x)^mask) << s)
        G = QuadraticMap.interpolate(n+2*s,s+t,raw)
        mixed = G.pairs.copy()
        for i in range(n):
            for j in range(n,G.n):
                mixed[i,j] = rng.getrandbits(t) << s
        G = QuadraticMap(G.n,G.m,G.constant,G.linear,mixed)
        attained = {source.value(i) for i in range(8)}
        for positive in (True,False):
            target = source.value(5) if positive else next(y for y in range(1 << t) if y not in attained)
            H,y,c,shift = disguise(G,target << s,rng)
            step = pfaffian_slice(H,y)
            check(step is not None and len(step[1]) == n)
            pts = points(step)
            check({compose(z,c)^shift for z in pts} == set(range(8)))
            check({compose(z,c)^shift for z in pts if H.value(z)==y} ==
                  {i for i in range(8) if source.value(i)==target})
            reports.append(dict(degree=s, shifts=shifts, mask_dimensions=widths, positive=positive))
    full,_ = high_rank_padding(QuadraticMap(0,4,0,[],{}),0,half_degree=4)
    words = pfaffian_kernel(full)
    dimension = rank(sum(((v >> (i*(full.m+1))) & 1) << i for i in range(full.m)) for v in words)
    check(dimension==8 and pfaffian_slice(full,0) is None)
    return dict(hidden=reports, full_mask_diagonal=dimension)


GADGETS = {
    7: ([122,110,121,108,7,11,10],
        [46,106,21,94,103,85,109,39,32,77,27,77,4,74,87,20,127,55,81,50,102],6),
    9: ([95,213,76,22,119,78,241,108,85],
        [231,109,70,174,59,95,47,197,32,247,101,47,184,43,68,116,51,201,165,
         228,66,87,171,73,127,179,100,161,60,218,162,58,64,253,251,223],7),
}


def pad_outputs(F,target,A):
    h, width = A.n,A.m
    def raw(z):
        y = F.value(z & ((1 << F.n)-1))
        result = 0
        for j in range(F.m):
            v = (z >> (F.n+j*h)) & ((1 << h)-1)
            result |= (A.value(v) ^ (((y >> j) & 1) << (width-1))) << (j*width)
        return result
    new_target = sum(((target >> j) & 1) << ((j+1)*width-1) for j in range(F.m))
    return QuadraticMap.interpolate(F.n+h*F.m,width*F.m,raw), new_target


def gadgets():
    report = []
    for h,(lin,coeff,k) in GADGETS.items():
        A = QuadraticMap(h,k+1,0,lin,dict(zip(combinations(range(h),2),coeff)))
        low = (1 << k)-1
        controls = QuadraticMap(h,k,0,[v & low for v in lin],{p:v & low for p,v in A.pairs.items()})
        check([z for z in range(1 << h) if controls.value(z)==0] == [0])
        pf = reference_pf_rank(A)
        check(not pfaffian_kernel(A) and pf==(k+1)*(k+2)//2)
        triples = list(combinations(range(h),3))
        cubic = rank(sum(((A.pairs[tuple(j for j in p if j!=i)] >> a) & 1) << r
                         for r,p in enumerate(triples) if i in p) for i in range(h) for a in range(k+1))
        check(cubic_slice(controls,0)==((0,[]) if h==7 else None))
        check(degree_slice(controls,0,4)==(0,[]))
        if h==9:
            check(cubic==72)
        for positive in (True,False):
            clauses = [[(1,1)],[(1,int(positive))]]
            source = compile_clauses(1,clauses)
            original = {x for x in range(2) if all(any((x & v).bit_count()%2 == b for v,b in c) for c in clauses)}
            G,target = pad_outputs(source,0,A)
            H,y,cols,shift = disguise(G,target,Random(115+h+positive))
            check(not pfaffian_kernel(H))
            step = cubic_slice(H,y)
            if h==9:
                check(step is None)
                step = degree_slice(H,y,4)
            check(step is not None)
            check({compose(z,cols)^shift for z in points(step) if H.value(z)==y}==original)
            check(not points(step) or all(compose(z,cols)^shift < 2 for z in points(step)))
        report.append(dict(variables=h, control_zeros=[0], pfaffian_rank=pf, cubic_leading_rank=cubic,
                           sufficient_degree=3 if h==7 else 4, disguised_signed_targets=2))
    return report


def unresolved():
    rng = Random(40)
    n,m = 24,18
    F = QuadraticMap(n,m,rng.getrandbits(m),[rng.getrandbits(m) for _ in range(n)],
                     {p:rng.getrandbits(m) for p in combinations(range(n),2)})
    planted = rng.getrandbits(n)
    target = F.value(planted)
    status, witness, _ = solve(F,target,degree=4)
    check((planted,target)==(11718426,211615) and status=="OUTSIDE" and witness is None)
    return dict(variables=n, outputs=m, target=target, known_witness=planted, degree_four_solver=status)


if __name__ == "__main__":
    print(json.dumps(dict(arbitrary=arbitrary(), former_miss=previous_miss(), masks=masks(),
                          gadgets=gadgets(), unresolved=unresolved()),indent=2))
