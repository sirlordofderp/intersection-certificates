"""Exact truth-table oracles for the full-affine-span SAT reduction and dense benchmark."""
import json
from itertools import combinations
from random import Random

from check_norm_contraction import rank
from full_span_target import full_span_cnf, full_span_target, recover
from quadratic_witness import QuadraticMap, compile_clauses


def check(ok):
    if not ok:
        raise AssertionError("full span regression")


def truth_sweep(F,target,low):
    """Exhaust every assignment. Process low bits together and visit high bits in Gray order."""
    low = min(low,F.n)
    full = (1 << (1 << low))-1
    axes = [(full // ((1 << (1 << i))+1)) << (1 << i) for i in range(low)]
    def add(words, mask, table):
        for j in range(F.m):
            if mask >> j & 1:
                words[j] ^= table
    words = [0]*F.m
    add(words,F.constant ^ target,full)
    for i,table in enumerate(axes):
        add(words,F.linear[i],table)
    for i,j in combinations(range(low),2):
        add(words,F.pairs.get((i,j),0),axes[i]&axes[j])
    changes = []
    for h in range(low,F.n):
        toggled = [0]*F.m
        add(toggled,F.linear[h],full)
        for i,table in enumerate(axes):
            add(toggled,F.pairs.get((i,h),0),table)
        changes.append(toggled)
    models, high = [],0
    for count in range(1 << (F.n-low)):
        if count:
            bit = (count & -count).bit_length()-1
            correction = 0
            for j in range(F.n-low):
                if j!=bit and high >> j & 1:
                    i,k = sorted((j+low,bit+low))
                    correction ^= F.pairs.get((i,k),0)
            for j,table in enumerate(changes[bit]):
                words[j] ^= table
            add(words,correction,full)
            high ^= 1 << bit
        match = full
        for table in words:
            match &= ~table
        while match:
            selected = match & -match
            models.append((high << low) | (selected.bit_length()-1))
            match ^= selected
    return sorted(models)


def reductions():
    rng = Random(38090)
    total = 0
    for n in range(4):
        for m in range(4):
            F = QuadraticMap(n,m,rng.getrandbits(m),[rng.getrandbits(m) for _ in range(n)],
                             {p:rng.getrandbits(m) for p in combinations(range(n),2)})
            for target in range(1 << m):
                H = full_span_target(F,target)
                src = {x for x in range(1 << n) if F.value(x)==target}
                models = truth_sweep(H,0,5)
                check(models==[z for z in range(1 << H.n) if H.value(z)==0])
                check(len(models)==2*(1 << n)*len(src))
                check({recover(F,target,z) for z in models}==src)
                if models:
                    check(rank(z^models[0] for z in models)==H.n)
                total += 1
    signed = []
    for bit in (0,1):
        clauses = [[(1,1)],[(1,bit)]]
        F = compile_clauses(1,clauses)
        H = full_span_target(F,0)
        models = truth_sweep(H,0,2)
        for point in models:
            z = recover(F,0,point)
            check(all(any((z & a).bit_count()%2==b for a,b in c) for c in clauses))
        signed.append(bool(models))
    check(signed==[False,True])
    return dict(exhaustive_targets=total,signed_nonempty=signed)


def dense():
    rng = Random(40)
    n,m = 24,18
    F = QuadraticMap(n,m,rng.getrandbits(m),[rng.getrandbits(m) for _ in range(n)],
                     {p:rng.getrandbits(m) for p in combinations(range(n),2)})
    target = F.value(rng.getrandbits(n))
    models = truth_sweep(F,target,12)
    check(11718426 in models and all(F.value(z)==target for z in models))
    basis = []
    for z in models:
        if not basis or rank(x^basis[0] for x in [*basis,z])==len(basis):
            basis.append(z)
    check(len(basis)==n+1)
    # An independently checkable dual-code certificate. Bit j of the
    # syndrome is the parity of the intersection with row j.
    rows = [14019603,11130030,12003148]
    weights = [(a^b^c).bit_count() for a in (0,rows[0]) for b in (0,rows[1])
               for c in (0,rows[2]) if a or b or c]
    syndromes = {sum(((x & h).bit_count()%2) << j for j,h in enumerate(rows)) for x in models}
    check(min(weights)==13 and 1 not in syndromes)
    return dict(target=target,assignments_checked=1 << n,models=len(models),affine_dimension=n,
                nonmodel_coset=dict(rows=rows, syndrome=1, dual_minimum_weight=min(weights)),
                independent_witnesses=basis)


def signed_cnf():
    def accepts(clauses,z):
        return all(any(int(bool(z & a))==b for a,b in c) for c in clauses)
    rng = Random(7015)
    cases = [[],[[]],[[(1,0)],[(1,1)]],[[(1,1),(1,1),(1,1)]]]
    for _ in range(24):
        cases.append([[(1 << rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(1,4))]
                      for _ in range(3)])
    for clauses in cases:
        n = 3
        dim, encoded = full_span_cnf(n,clauses)
        models = [z for z in range(1 << dim) if accepts(encoded,z)]
        projection = {z % (1 << (2*n+1)) for z in models}
        def active(z):
            return (z if z >> (2*n) & 1 else z >> n) & ((1 << n)-1)
        check(projection=={z for z in range(1 << (2*n+1)) if accepts(clauses,active(z))})
        check(all(len(c)<=3 for c in encoded))
        if models:
            check(rank(z^models[0] for z in models)==dim)
    return dict(exhaustive_formulas=len(cases))


if __name__ == "__main__":
    print(json.dumps(dict(reductions=reductions(), signed_cnf=signed_cnf(), dense=dense()),indent=2))
