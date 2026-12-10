"""Linear-size reduction from signed CNF to a triangular read-twice binary pencil."""


def factors(clauses):
    names = sorted({abs(t) for c in clauses for t in c})
    if 0 in names:
        raise ValueError("literal zero")
    index = {v:i for i,v in enumerate(names)}
    by_sign = [[[], []] for _ in names]
    counter = len(names)
    clause_factors = []
    for clause in clauses:
        paths = []
        for t in clause:
            by_sign[index[abs(t)]][int(t > 0)].append((counter, 1))
            paths.append([(counter, 0)])
            counter += 1
        clause_factors.append(paths)
    variable_factors = [[[(i, 1), *pos], [(i, 0), *neg]]
                        for i,(neg,pos) in enumerate(by_sign)]
    return names, counter, variable_factors + clause_factors


def compile_network(clauses):
    """DAG arcs (u,i,c) have weight c XOR y_i, or constant c for i=None."""
    names, counter, stages = factors(clauses)
    incoming = [[]]
    last = 0
    for paths in stages:
        ends = []
        for path in paths:
            v = last
            for i,c in path:
                incoming.append([(v, i, c)])
                v = len(incoming)-1
            ends.append((v, None, 1))
        incoming.append(ends)
        last = len(incoming)-1
    return names, counter, incoming


def evaluate(incoming, controls):
    states = [1]
    for arcs in incoming[1:]:
        bit = 0
        for u, i, c in arcs:
            weight = c if i is None else c ^ (controls >> i & 1)
            bit ^= states[u] & weight
        states.append(bit)
    return states[-1]


# Two GF(2) registers, columns packed in two bits each.
IDENTITY = 9


def multiply(left, right):
    def apply(v):
        return ((left & 3) if v & 1 else 0) ^ ((left >> 2) if v & 2 else 0)
    return apply(right & 3) | (apply(right >> 2) << 2)


def compile_tape(stages, nvars):
    tape = []
    pending = IDENTITY
    for paths in stages[:nvars]:
        positive, negative = paths
        i = positive[0][0]
        # The source bit routes the product to exactly one of two lanes.
        tape.append((i, multiply(1,pending), multiply(2,pending)))
        for flag,_ in positive[1:]:
            tape.append((flag,IDENTITY,8))
        for flag,_ in negative[1:]:
            tape.append((flag,IDENTITY,1))
        pending = 5  # add lanes into first; clear second
    for paths in stages[nvars:]:
        pending = multiply(1,pending)
        for path in paths:
            flag = path[0][0]
            # On a selected occurrence add the first lane to the second.
            tape.append((flag,pending,multiply(11,pending)))
            pending = IDENTITY
        pending = multiply(4,pending)  # accumulated parity becomes the product
    return tape, pending


def span(records):
    pivots, kept = {}, []
    for matrix, word in records:
        value = matrix
        while value:
            j = value.bit_length()-1
            if j not in pivots:
                pivots[j] = value
                kept.append((matrix,word))
                break
            value ^= pivots[j]
    return kept


def nested_probe(tape, tail, budget):
    """Exact transfer spans for nested components of alternating pairs."""
    positions = {}
    for j,(i,_,_) in enumerate(tape):
        positions.setdefault(i, []).append(j)
    if any(len(p)>2 for p in positions.values()):
        raise ValueError("expected at most two occurrences of each control")
    parent = {i:i for i in positions}
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    pairs = [(i,p[0],p[1]) for i,p in positions.items() if len(p)==2]
    for a,(i,s,t) in enumerate(pairs):
        for j,u,v in pairs[a+1:]:
            if s<u<t<v or u<s<v<t:
                parent[root(i)] = root(j)
    members = {}
    for i in positions:
        members.setdefault(root(i), []).append(i)
    maximum = max(map(len,members.values()), default=0)
    if maximum > budget.bit_length()-1:
        return "OUTSIDE", None, maximum
    end = {g:max(positions[i][-1] for i in group) for g,group in members.items()}
    # Each child component lies in one gap of its parent. A root sentinel
    # collects disjoint outer components. Process children before parents.
    tree = {None:[]}
    stack = [None]
    for j,(i,_,_) in enumerate(tape):
        g = root(i)
        if g not in tree:
            tree[stack[-1]].append((False,g))
            tree[g] = []
            stack.append(g)
        if stack[-1] != g:
            raise ArithmeticError("invalid crossing-component decomposition")
        tree[g].append((True,j))
        if j == end[g]:
            stack.pop()
    bases = {}
    for g,items in reversed(list(tree.items())):
        group = members.get(g, [])
        output = []
        for pick in range(1 << len(group)):
            path = sum(1 << i for k,i in enumerate(group) if pick >> k & 1)
            basis = [(IDENTITY,path)]
            for local,index in items:
                if local:
                    i,lo,hi = tape[index]
                    options = [(hi if path >> i & 1 else lo, 0)]
                else:
                    options = bases[index]
                basis = span((multiply(after,before), x|y)
                             for before,x in basis for after,y in options)
            output = span([*output,*basis])
        bases[g] = output
    for mat,word in bases[None]:
        if multiply(tail,mat) & 1:
            return "SAT",word,maximum
    return "UNSAT",None,maximum


def solve_tape(clauses):
    from ternary_transfer import regular_probe
    names, _, stages = factors(clauses)
    tape,tail = compile_tape(stages,len(names))
    state,word = regular_probe(tape,tail,(len(tape)+2)**2)
    if state == "OUTSIDE":
        state,word,_ = nested_probe(tape,tail,len(tape)+2)
    if state == "SAT":
        model = {v:bool(word >> i & 1) for i,v in enumerate(names)}
        if not all(any(model[abs(t)] == (t>0) for t in c) for c in clauses):
            raise ArithmeticError("tape witness failed original clauses")
        return state,model
    return state,None
