"""Finite controls for coded_transport.py. Python 3.10+ standard library."""
from itertools import combinations
from math import comb
from random import Random
import json
from coded_transport import parameters,encode,decode,read_centers,satisfies


def support_checks():
    # Enumerate every support on <=4 bits. Compute the smallest upper-face
    # radius and test the deletion chains without enumerating polynomials.
    n = 4
    count = [0]*(n+1)
    for mask in range(1,1<<(1<<n)):
        good = [x for x in range(1<<n) if mask>>x & 1]
        t = 0
        for x in good:
            a = x
            while True:
                if not mask>>a & 1:
                    best = min((y^a).bit_count() for y in good if y&x==y and y&a==a)
                    t = max(t,best)
                if not a:
                    break
                a = (a-1)&x
        count[t] += 1
        seen = set()
        for x in sorted(good,key=int.bit_count):
            if x.bit_count()>t:
                assert any((x&y)==y and (x^y).bit_count()<=t+1 for y in seen)
            seen.add(x)
    return count


def antipodes():
    for n in range(2,10):
        # Product of (1-x_i) minus (-1)^n times the full monomial.
        support = []
        for x in range(1<<n):
            total = sum((-1)**s.bit_count() for s in range((1<<n)-1) if x&s==s)
            if total:
                support.append(x)
        assert support==[0,(1<<n)-1]
        assert [x for x in range(1<<n)
                if not ((x^(x>>1)) & ((1<<(n-1))-1))]==support
    return 8


def noise_trials():
    rng=Random(2707)
    trials=0
    distances={}
    for b in range(1,9):
        p,w=parameters(b)
        n=p*w
        radius=n//16
        words=[encode(b,m) for m in range(1<<b)]
        minimum=min((x^y).bit_count() for x,y in combinations(words,2))
        assert minimum >= (p-b+1)*w//2
        distances[str(b)]=minimum
        for word in words:
            # Concentrate errors in consecutive inner blocks, then scatter.
            for errors in (0,(1<<radius)-1,sum(1<<i for i in rng.sample(range(n),radius))):
                observed=word^errors
                matches=[i for i,c in enumerate(words) if (c^observed).bit_count()<=radius]
                assert len(matches)==1 and decode(b,observed)==matches[0]
                trials+=1
    return dict(messages_with_noise=trials,minimum_distance=distances)


def centers():
    # 4 different heavy settings and t light errors. The true hit in each
    # slice is hidden at weight t, with a degree-t indicator on those bits.
    b=8
    p,w=parameters(b)
    n=p*w
    t=n//16
    choices=[23,53,71,239]
    words=[encode(b,m) for m in choices]
    def predict(z):
        return words[z&3]^((z>>2)^((1<<t)-1))
    effects=[n,n]+[1]*t
    signed=[(1,2,-3),(-4,5),(2,-7,8),(-2,4,5)]
    expected=sorted(m for m in choices if all(any(((m>>(abs(a)-1))&1)==(a>0)
                    for a in c) for c in signed))
    assert 0<len(expected)<4
    assert read_centers(b,signed,predict,effects,t,2)==expected
    assert read_centers(b,signed,predict,effects,t,1) is None
    assert read_centers(b,[(1,),(-1,)],predict,effects,t,2)==[]
    # Empty list on a satisfiable formula is possible without the promise.
    assert satisfies([(1,)],1)
    assert read_centers(b,[(1,)],lambda x:encode(b,0),[0],1,0)==[]
    return dict(bits=n,heavy=2,light=t,centers=4,light_patterns=1<<t,
                verified_messages=expected,cap_declined=True,yes_miss=True)


def one_sided():
    # One extra guard bit required to be zero. Keep every codeword when
    # the guard is zero; otherwise overwrite everything with zero.
    b=4
    p,w=parameters(b)
    words={encode(b,m) for m in range(1<<b)}
    def repair(x):
        return 0 if x&1 else x
    assert {repair(c<<1) for c in words}=={c<<1 for c in words}
    assert {repair((c<<1)|1) for c in words}=={0}
    return dict(fixed_messages=len(words),visible_on_guard=1,code_bits=p*w)


if __name__=='__main__':
    print(json.dumps(dict(supports_by_radius=support_checks(),antipodes=antipodes(),
                          decoding=noise_trials(),recovery=centers(),guard=one_sided()),indent=2))
