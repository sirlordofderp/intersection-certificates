"""Replay deterministic finite checks for the transfer note. Python >= 3.10."""
import json
from itertools import combinations, product
from math import prod, isqrt
from random import Random
from recurrence_detector import masks, flats_from_cnf, certificate, recover, satisfies, value, hits

def independent_rank(rows, width):
    # Fraction-free elimination of the full truth-table restriction.
    mat=list(rows)
    r=0
    for j in range(width):
        pivot=next((i for i in range(r,len(mat)) if mat[i][j]),None)
        if pivot is None:
            continue
        mat[r],mat[pivot]=mat[pivot],mat[r]
        a=mat[r]
        for i in range(r+1,len(mat)):
            b=mat[i]
            if b[j]:
                mat[i]=[x*a[j]-y*b[j] for x,y in zip(b,a)]
        r+=1
    return r

def confirm(ps, budget, flats, models):
    cols=[m for m in range(1<<len(ps)) if prod(p-1 for i,p in enumerate(ps) if m>>i&1)<=budget]
    assert set(cols)=={m for m,w in masks(ps,budget)}
    rows=[[(-1)**((m&x).bit_count()) for m in cols] for x in range(1<<len(ps)) if x not in models]
    coeffs=certificate(ps,budget,flats)
    assert bool(coeffs)==(independent_rank(rows,len(cols))<len(cols))
    if coeffs:
        for center in range(1<<len(ps)):
            assert not value(coeffs,center) or center in models
            witness=recover(ps,budget,coeffs,center)
            assert witness in models and witness^center in cols
        assert len(models)>=2**(len(ps)-max(x.bit_count() for x in coeffs))
    return int(bool(coeffs))

def all_three():
    ps=[3,5,7]
    budgets=sorted({w for _,w in masks(ps,48)})
    count=0
    for table in range(256):
        models={x for x in range(8) if table>>x&1}
        formula=[tuple((-1 if x>>i&1 else 1)*(i+1) for i in range(3)) for x in range(8) if x not in models]
        flats=flats_from_cnf(formula)
        for b in budgets:
            count+=confirm(ps,b,flats,models)
        if models:
            # A rational sequence made from the Boolean truth table.
            # Its order is the degree of the denominator of sum a_t z^t.
            # Compute by testing divisibility by each cyclotomic factor
            # of z^105 - 1. Use exact monic division.
            seq=[int(sum((int(t%p==0)<<i) for i,p in enumerate(ps)) in models) for t in range(105)]
            order=sum(len(h)-1 for h in cyclotomic105() if remainder(seq,h)!=[0])
            assert order>=1
            for center in range(8):
                assert any(x in models for x in hits(ps,order,center))
    return dict(predicates=256,budgets=budgets,checks=256*len(budgets),certificates=count,nonempty_periodic=255)

def divide(a,h):
    a=a.copy()
    b=[0]*max(1,len(a)-len(h)+1)
    for i in range(len(a)-len(h),-1,-1):
        c=b[i]=a[i+len(h)-1]
        for j,v in enumerate(h):
            a[i+j]-=c*v
    while len(a)>1 and a[-1]==0:
        a.pop()
    return b,a

def remainder(a,h):
    return divide(a,h)[1]

def cyclotomic105():
    factors={}
    for d in (1,3,5,7,15,21,35,105):
        f=[-1]+[0]*(d-1)+[1]
        for e,g in factors.items():
            if d%e==0:
                f,r=divide(f,g)
                assert r==[0]
        factors[d]=f
    return factors.values()

def random_flats():
    rng=Random(748)
    count=0
    for _ in range(300):
        ps=[3,5,7,11,13]
        flats=[[(rng.randrange(32),rng.randrange(2)) for _ in range(rng.randrange(1,6))] for _ in range(rng.randrange(1,9))]
        models={x for x in range(32) if satisfies(flats,x)}
        count+=confirm(ps,rng.choice([1,4,8,12,24,48,120,360]),flats,models)
    return dict(cases=300,certificates=count)

def pair_or():
    # Rebuild the signed benchmark from research/check_switched_pencil.py.
    # The four clauses for each gate exclude exactly the four wrong triples.
    clauses=[(-i,-i-1,-i-2) for i in range(1,12)]
    for j,(a,b) in enumerate(combinations(range(1,14),2),14):
        for x,y in product(range(2),repeat=2):
            z=(x|y)^(j==14)
            clauses.append((-a if x else a,-b if y else b,j if z else -j))
    models=set()
    image=set()
    def lift(base):
        word=base
        for i,(a,b) in enumerate(combinations(range(13),2),13):
            word|=((((base>>a)|(base>>b))&1)^(i==13))<<i
        return word
    for base in range(8192):
        word=lift(base)
        ok=all(any(bool(word>>(abs(lit)-1)&1)==(lit>0) for lit in clause) for clause in clauses)
        assert ok==(not (base & (base>>1) & (base>>2)))
        if ok:
            models.add(word)
        out=0
        for i in range(13):
            if i<2 or ((out>>(i-2))&3)!=3:
                out |= base & (1<<i)
        image.add(lift(out))
        if ok:
            assert out==base
    assert image==models
    models=len(models)
    # Independent count of words without 111 via their final run of ones.
    counts=[1,2,4]
    for _ in range(3,14):
        counts.append(sum(counts[-3:]))
    assert models==counts[13]==3136
    d=91-(models.bit_length()-1)
    primes=[i for i in range(3,1000,2) if all(i%j for j in range(2,isqrt(i)+1))]
    price=prod(p-1 for p in primes[:d])
    r=isqrt(price-1)+1
    assert (r-1)**2<price<=r*r and price>2**556
    return dict(variables=91,clauses=len(clauses),base_inputs=8192,models=models,decoded_image=len(image),degree_at_least=d,
                order_at_least=r,order_exceeds_power_of_two=r.bit_length()-1)

def disjoint():
    # Polynomial-size failure scores coexist with large detector lower bounds.
    rows=[]
    for m in [1,2,4,8,16,32]:
        primes=[p for p in range(3,1000,2) if all(p%d for d in range(2,isqrt(p)+1))][:3*m]
        price=prod(primes[3*i]-1 for i in range(m))
        rows.append(dict(clauses=m,models=7**m,recurring_order_at_least=isqrt(price-1)+1,
                         score_order_at_most=sum(prod(primes[i:i+3]) for i in range(0,3*m,3))))
    return rows

def growing_sequence():
    # A repeated-root example with two nonconstant exponential factors.
    # The shift annihilator is (X^3-8)^2 (X^5-243).
    ps=[3,5,127,131,137]
    def term(t):
        return (t+1)*2**t*(t%3==0) + 3**t*(t%5==0)
    seq=[term(t) for t in range(271)]
    for step,scale in [(3,8),(3,8),(5,243)]:
        seq=[y-scale*x for x,y in zip(seq,seq[step:])]
    assert len(seq)==260 and not any(seq)
    allowed={s for s,w in masks(ps,11**2)}
    assert allowed=={0,1,2,3}
    for center in range(32):
        assert any(w&3 for w in hits(ps,11,center))
    # Zero kernel and a failed bounded search may occur on a YES instance.
    flats=flats_from_cnf([(3,)])
    assert certificate(ps,121,flats) is None and satisfies(flats,4)
    assert not any(satisfies(flats,w) for w in hits(ps,11))
    return dict(annihilator_order=11,checked_shifts=len(seq),centers=32,masks=len(allowed),
                satisfiable_miss=True)

if __name__=='__main__':
    print(json.dumps(dict(truth_tables=all_three(),affine=random_flats(),benchmark=pair_or(),
                          disjoint=disjoint(),growing=growing_sequence()),indent=2))
