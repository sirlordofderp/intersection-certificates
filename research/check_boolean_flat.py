"""Differential controls for rational moment-oracle recovery."""
from fractions import Fraction
import json
from math import comb
from random import Random

from boolean_flat import recover_moments
from local_selector import holds


def check(ok):
    if not ok:
        raise AssertionError("flat recovery regression")


def finite_measure(n, points, weights):
    signs = [((1 << n)-1)^x for x in points]
    total = sum(weights)
    def mean(mask):
        return Fraction(sum(w * (-1 if (mask&x).bit_count()%2 else 1)
                            for w,x in zip(weights,signs)),total)
    return mean


def main():
    rng = Random(15485863)
    runs = 0
    for _ in range(80):
        n = rng.randint(3,7)
        r = rng.randint(1,7)
        points = rng.sample(range(1 << n),r)
        weights = [rng.randint(1,9) for _ in points]
        rows = []
        for j in range(14):
            row = tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1),3))
            if all(holds([row],x) for x in points):
                rows.append(row)
        state,model,_ = recover_moments(n,rows,max(2,r.bit_length()),r,finite_measure(n,points,weights))
        check(state=="SAT" and model in points and holds(rows,model))
        runs += 1

    d=4
    uniform = lambda mask: int(mask==0)
    state,_,boundary = recover_moments(d,[],d,2**d,uniform)
    check(state=="OUTSIDE" and boundary["reason"]=="nonflat" and boundary["rank"]==2**d)
    check(boundary["new_support"] == list(range(1,d+1)))
    state,_,_ = recover_moments(d,[],d+1,2**d,uniform)
    check(state=="SAT")
    n=24
    points = rng.sample(range(1 << n),10)
    depth = 4
    state,model,wide = recover_moments(n,[],depth,10,finite_measure(n,points,list(range(1,11))))
    check(state=="SAT" and model in points)
    full = sum(comb(n,j) for j in range(2*depth+1))
    check(wide["queries"] < full)
    # Deliberately give an oracle inconsistent with a necessary clause.
    state,_,_ = recover_moments(3,[(1,)],2,1,finite_measure(3,[0],[1]))
    check(state=="OUTSIDE")
    print(json.dumps(dict(finite_measure_recoveries=runs,nonflat_at_equality=boundary,
                          wide=dict(**wide,dense_table_entries=full)),indent=2))


if __name__=="__main__":
    main()
