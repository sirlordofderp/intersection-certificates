"""Direct truth-table oracles for the signed compiler, switch solver and reduction."""
from itertools import combinations, product
import json
from random import Random

from block_profiles import solve_profiles
from read_twice_network import (compile_network, compile_tape, evaluate, factors, nested_probe,
                                solve_tape, IDENTITY)
from switched_pencil import chart, solve_switched, switch_tables, probe_basis
from ternary_transfer import regular_probe, solve_fourier
from fibre_projection import directions, extend, project, row_space, solve_factors, solve_projected


def holds(formula, word):
    return all(any(bool(word >> (abs(t)-1) & 1) == (t>0) for t in c) for c in formula)


def table(scope, allowed):
    return [tuple(-j if bit else j for j,bit in zip(scope,v))
            for v in product(range(2), repeat=len(scope)) if not allowed(*v)]


def exhaustive():
    rng = Random(45210)
    families = [[], [()], [(1,),(-1,)], [(1,1,-1)], [(1,),(-1,2)]]
    for _ in range(500):
        n = rng.randint(1,6)
        families.append([tuple(rng.choice([-1,1])*rng.randint(1,n)
                               for _ in range(rng.randint(1,4))) for _ in range(rng.randrange(14))])
    counts = dict(SAT=0, UNSAT=0, OUTSIDE=0)
    for formula in families:
        n = max((abs(t) for c in formula for t in c), default=0)
        models = {x for x in range(1 << n) if holds(formula,x)}
        state, model = solve_switched(formula)
        counts[state] += 1
        if state == "SAT":
            assert sum(1 << (j-1) for j in model if model[j]) in models
        if state == "UNSAT":
            assert not models
        fs, fm = solve_fourier(formula)
        if n <= 3:
            assert fs != "OUTSIDE"
        if fs != "OUTSIDE":
            assert (fs=="SAT") == bool(models)
        if fm is not None:
            assert sum(1 << (j-1) for j in fm if fm[j]) in models
        ps, pm = solve_projected(formula)
        if ps != "OUTSIDE":
            assert (ps == "SAT") == bool(models)
        if pm is not None:
            assert sum(1 << (j-1) for j in pm if pm[j]) in models
    assert solve_switched([(10**65,)]) == ("SAT", {10**65:True})
    return counts


def fibres():
    rng = Random(81419)
    examined = projected = proper = 0
    def value(f, w):
        return sum(-c if (m&w).bit_count()%2 else c for m,c in f.items())%3
    for _ in range(450):
        n = rng.randint(1,6)
        size = 1 << n
        fs = [{s: rng.choice((1,2)) for s in rng.sample(range(size),rng.randint(1,min(size,9)))}
              for _ in range(rng.randint(1,5))]
        status, word = solve_factors(fs, size)
        assert (status == "SAT") == any(all(value(f,w) for f in fs) for w in range(size))
        assert status != "OUTSIDE" and (word is None or all(value(f,word) for f in fs))
        # Compare projected relations on every exterior context with direct enumeration.
        other = row_space(rng.randrange(size) for _ in range(rng.randrange(n+1)))
        reduced = project(fs[0],other,size)
        if reduced is None:
            continue
        projected += 1
        proper += len(reduced)>1
        for w in range(size):
            same = lambda v: all(((v^w)&m).bit_count()%2==0 for m in other.values())
            good = any(same(v) and value(fs[0],v) for v in range(size))
            assert good == bool(value(reduced,w))
            if good:
                v = extend(fs[0],other,w)
                assert same(v) and value(fs[0],v)
            examined += 1
    # Every factor shares a growing-dimensional space, plus a private singleton.
    n = 64
    fs = [{**{1 << j:1 for j in range(n)},1 << (n+i):1} for i in range(n)]
    status, word = solve_factors(fs, 2)
    assert status=="SAT" and all(value(f,word) for f in fs)
    # Each cyclic NAE clause lies in the direction span of all the others.
    n = 24
    cyclic = [{1 << ((i+j)%n):1 for j in range(3)} for i in range(n)]
    alternate = sum(1 << j for j in range(0,n,2))
    assert all(value(f,alternate) for f in cyclic)
    for i,f in enumerate(cyclic):
        other = row_space(m for j,g in enumerate(cyclic) if i!=j for m in directions(g))
        assert project(f,other,1 << n) is None
    assert solve_factors(cyclic,128,joint=False)==("OUTSIDE",None)
    status, word = solve_factors(cyclic,128)
    assert status == "SAT" and all(value(f, word) for f in cyclic)
    return dict(systems=450, projected_tests=projected, proper_tests=proper,
                exhaustive_contexts=examined, shared_bits=64, cyclic_obstruction=n)


def network_checks():
    rng = Random(20295)
    cases = [[],[()],[(1,),(-1,)],[(1,1,-1),(1,1)]]
    for _ in range(36):
        cases.append([tuple(rng.choice((-1,1))*rng.randint(1,3) for _ in range(rng.randint(1,3)))
                      for _ in range(rng.randint(1,3))])
    evaluations = 0
    for formula in cases:
        names,k,dag = compile_network(formula)
        uses = [0]*k
        for v,arcs in enumerate(dag):
            for u,i,_ in arcs:
                assert u < v
                if i is not None:
                    uses[i] += 1
        assert all(count <= 2 for count in uses)
        found = set()
        for word in range(1 << k):
            if evaluate(dag,word):
                found.add(word & ((1 << len(names))-1))
        evaluations += 1 << k
        expected = {x for x in range(1 << len(names))
                    if holds(formula,sum(((x >> i)&1) << (v-1) for i,v in enumerate(names)))}
        assert found == expected
        tape,tail = compile_tape(factors(formula)[2],len(names))
        state, word, _ = nested_probe(tape,tail,1 << k)
        assert (state == "SAT") == bool(found)
        if word is not None:
            assert evaluate(dag,word) == 1
    return dict(formulas=len(cases), evaluations=evaluations)


def crossing_checks():
    rng = Random(50189)
    def act(mat,v):
        return sum((sum((mat >> (2*j+i)) & (v >> j) & 1 for j in range(2))%2) << i for i in range(2))
    for _ in range(400):
        k = rng.randrange(1,8)
        labels = list(range(k))+[i for i in range(k) if rng.randrange(4)]
        rng.shuffle(labels)
        tape = [(i,rng.randrange(16),rng.randrange(16)) for i in labels]
        tail = rng.randrange(16)
        def accepted(y):
            v = 1
            for i,lo,hi in tape:
                v = act(hi if y >> i & 1 else lo,v)
            return act(tail,v) & 1
        state,word,_ = nested_probe(tape,tail,1 << k)
        assert (state == "SAT") == any(accepted(y) for y in range(1 << k))
        if word is not None:
            assert accepted(word)
    tape = [(i,0,IDENTITY) for i in [*range(96),*reversed(range(96))]]
    assert nested_probe(tape,IDENTITY,2) == ("SAT",(1 << 96)-1,1)
    return dict(random_tapes=400, simultaneously_open=96, maximum_component=1)


def permutations():
    rng = Random(72613)
    def apply(matrix,v):
        return ((matrix & 3) if v & 1 else 0) ^ ((matrix >> 2) if v & 2 else 0)
    groups = [[m for m in range(16) if len({apply(m,v) for v in (0,1,2,3)})==size]
              for size in (2,4)]
    for _ in range(500):
        k = rng.randrange(1,7)
        tape = []
        for _ in range(rng.randrange(18)):
            matrices = rng.choice(groups)
            tape.append((rng.randrange(k),rng.choice(matrices),rng.choice(matrices)))
        tail = rng.randrange(16)
        def accepted(x):
            v = 1
            for i,l,h in tape:
                v = apply(h if x >> i & 1 else l,v)
            return apply(tail,v) & 1
        status,word = regular_probe(tape,tail,1 << k)
        assert status!="OUTSIDE" and (status=="SAT")==any(accepted(x) for x in range(1 << k))
        assert word is None or accepted(word)
    # Every pair crosses; each switch occurs a third time too.
    tape = [(i,9,6) for _ in range(3) for i in range(120)]
    status,word = regular_probe(tape,4,1)
    assert status=="SAT" and word.bit_count()%2
    # The order-three translation 14 followed by the fixed reset 4 checks
    # that one or two of the three signed literals were true.
    for triples, expected in [([(1,2,3),(-2,3,4)],"SAT"),(list(combinations(range(1,6),3)),"UNSAT")]:
        tape = []
        for clause in triples:
            for t in clause:
                tape.append((abs(t)-1,9 if t>0 else 14,14 if t>0 else 9))
            tape.append((0,4,4))
        state,word = regular_probe(tape,9,32)
        assert state==expected
        if word is not None:
            assert all(0 < sum(bool(word >> (abs(t)-1)&1)==(t>0) for t in c) < 3 for c in triples)
    return dict(exact_tapes=500, arbitrary_read_controls=120, fixed_reset_cases=2)


def matrices():
    rng = Random(12475)
    count = rejects = 0
    for _ in range(160):
        m,k = rng.randint(1,4),rng.randint(1,4)
        # Arbitrary local cycles, singular contexts and nonconstant right sides.
        updates = [[rng.getrandbits(m) if rng.randrange(3)==0 else 0 for _ in range(m)]
                   for _ in range(k)]
        tables = switch_tables(updates,m,1 << k)
        ordinary = {}
        rhs = {0:rng.getrandbits(m), 1:rng.getrandbits(m), (1 << k)-1:rng.getrandbits(m)}
        for y in range(1 << k):
            images = {}
            for z in range(1 << m):
                v = z
                for i,j in product(range(k),range(m)):
                    if y >> i & z >> j & 1:
                        v ^= updates[i][j]
                images[v] = z
            if len(images) < 1 << m:
                break
            b = 0
            for s,w in rhs.items():
                if (s & y) == s:
                    b ^= w
            ordinary[y] = images[b]
        assert (tables is None) == (len(ordinary) != 1 << k)
        if tables is None:
            rejects += 1
            continue
        for h in range(1 << m):
            got = probe_basis(tables,rhs,m+1,h)
            good = {y for y,z in ordinary.items() if (z & h).bit_count()%2}
            assert bool(good) == (got is not None)
            if got is not None:
                assert got[0] in good and got[1] == ordinary[got[0]]
            count += 1
    return dict(singular_families=rejects, exhaustive_probes=count)


def pair_code(n, rows):
    formula = list(rows)
    for j,(a,b) in enumerate(combinations(range(1,n+1),2),n+1):
        formula.extend(table([a,b,j], lambda x,y,z: x^y == z))
    return formula


def benchmark():
    # Prefix products, then a five-coordinate affine test. Every variable is an
    # original signed input coordinate of the program being tested.
    k = 3
    n = 2*k+5
    gates = []
    for i in range(k):
        parent = 1 if i==0 else k+1+i
        gates.extend(table([parent,2+i,k+2+i], lambda x,y,z: x*y==z))
    gates.extend(table(list(range(2*k+1,2*k+6)), lambda *bits: sum(bits)%2==1))
    encoded = pair_code(n,gates)
    status, model = solve_profiles(encoded)
    assert status == "SAT" and all(any(model[abs(t)] == (t>0) for t in c) for c in encoded)
    # A contradiction whose last output is x_1 ... x_k and whose right side
    # uses the *same* switches. Cover all choices without enumerating them.
    # z_0=x_1; z_i=x_i*z_(i-1); then z_final=1 together with x_1=0
    # is encoded by setting z_0 identically zero in the next system.
    depth = 70
    nvars = 2*depth+1
    bulk = [frozenset([1 << depth])]
    for i in range(depth):
        bulk.append(frozenset([1 << (depth+i+1), (1 << i) | (1 << (depth+i))]))
    probe = frozenset([0,1 << (2*depth)])
    assert chart(nvars,bulk,probe,True) == ("UNSAT",None)
    bulk[0] = frozenset([0,1 << depth])
    state, raw = chart(nvars,bulk,probe,True)
    assert state=="SAT" and raw == (1 << nvars)-1
    separate = pair_code(11,[(-1,-2,-3),(-4,-5,-6),(7,8,9)])
    assert solve_switched(separate)[0] == "SAT"
    hard = pair_code(11,[(-i,-i-1,-i-2) for i in range(1,10)]+[(1,2,3)])
    assert holds(hard, sum(1 << (j-1) for j in [1, *(v for v,p in
        enumerate(combinations(range(1,12),2),12) if 1 in p)]))
    assert solve_switched(hard) == ("OUTSIDE",None)
    assert solve_tape(hard) == ("OUTSIDE",None)
    assert solve_fourier(hard)[0] == "SAT"
    n = 13
    nonlinear = [(-i,-i-1,-i-2) for i in range(1,n-1)]
    for j,(a,b) in enumerate(combinations(range(1,n+1),2),n+1):
        nonlinear.extend(table([a,b,j],lambda x,y,z: (x|y)^int(j==n+1)==z))
    assert holds(nonlinear,1 << n)
    assert not holds(nonlinear,0) and not holds(nonlinear,(1 << 91)-1)
    for solver in (solve_switched, solve_fourier, solve_tape):
        assert solver(nonlinear) == ("OUTSIDE",None)
    repaired, lifted = solve_profiles(nonlinear)
    assert repaired=="SAT" and holds(nonlinear,sum(1 << (j-1) for j,b in lifted.items() if b))
    # Reproduce the previous measured exit, without needing a huge block scan.
    hamming = []
    for i in range(3):
        hamming.extend(table([j for j in range(1,8) if j >> i & 1], lambda *v: sum(v)%2==0))
    assert solve_profiles(hamming,2,switched=False) == ("OUTSIDE",None)
    assert solve_profiles(hamming,2)[0] == "SAT"
    return dict(signed_variables=len(model), signed_rows=len(encoded), prefix_degree=depth,
                affine_projection_rescue=66, fibre_projection_rescue=len(lifted), previous_hamming_exit="SAT")


if __name__ == "__main__":
    print(json.dumps(dict(signed=exhaustive(), matrices=matrices(),
                          read_twice=network_checks(), crossing=crossing_checks(), ternary=permutations(),
                          fibres=fibres(),benchmark=benchmark()),indent=2))
