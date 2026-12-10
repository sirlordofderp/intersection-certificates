"""Project independent SAT variables and recognize coverable families of 2-SAT cases."""
from collections import deque

from local_selector import holds, implication_paths, normalize, two_sat_model


def tail_graph(n, rows):
    """Build a 2-CNF background and graph of disjunctions between binary tails."""
    incident = [[] for _ in range(n+1)]
    for row in rows:
        for k in row:
            incident[abs(k)].append((k,row))
    def priority(v):
        uses = incident[v]
        private = len(uses) == 2 and uses[0][0] == -uses[1][0]
        return (not private, -len(uses), v)
    pivots = set()
    blocked = set()
    for v in sorted(range(1,n+1),key=priority):
        if incident[v] and v not in blocked:
            pivots.add(v)
            for _,row in incident[v]:
                blocked.update(abs(k) for k in row)
    tails = {v: ([],[]) for v in pivots}
    background = set()
    edges = set()

    def add_pair(left, right):
        union = set(left+right)
        if any(-k in union for k in union):
            return
        if len(union) <= 2:
            background.add(tuple(sorted(union)))
        else:
            edges.add(tuple(sorted((left,right))))

    for row in rows:
        pivot = next((k for k in row if abs(k) in pivots),None)
        if pivot is not None:
            tails[abs(pivot)][int(pivot>0)].append(tuple(k for k in row if k != pivot))
        elif len(row) <= 2:
            background.add(row)
        else:
            add_pair(row[:1],row[1:])
    for neg,pos in tails.values():
        for left in pos:
            for right in neg:
                add_pair(left,right)

    vertices = sorted({v for edge in edges for v in edge})
    index = {v:i for i,v in enumerate(vertices)}
    neighbors = [0]*len(vertices)
    for left,right in edges:
        i,j = index[left],index[right]
        neighbors[i] |= 1 << j
        neighbors[j] |= 1 << i
    return sorted(background), vertices, neighbors, tails


def complete(independent, neighbors):
    for i,adjacent in enumerate(neighbors):
        if not adjacent & independent:
            independent |= 1 << i
    return independent


def maximal_sets(neighbors):
    """Polynomial work per expanded set, with duplicate suppression."""
    first = complete(0,neighbors)
    queue = deque([first])
    seen = {first}
    while queue:
        current = queue.popleft()
        yield current
        for i,adjacent in enumerate(neighbors):
            if current >> i & 1:
                continue
            child = complete((current & ~adjacent) | (1 << i),neighbors)
            if child not in seen:
                seen.add(child)
                queue.append(child)


def pairwise_attempt(n, background, vertices, neighbors):
    """Solve a necessary Boolean abstraction, then check its selected tails together."""
    binary = [(i+1,j+1) for i,mask in enumerate(neighbors)
              for j in range(i) if mask >> j & 1]
    for i,left in enumerate(vertices):
        if two_sat_model(n,background + [left]) is None:
            binary.append((-i-1,))
            continue
        for j in range(i):
            if two_sat_model(n,background + [left,vertices[j]]) is None:
                binary.append((-i-1,-j-1))
    chosen = two_sat_model(len(vertices),binary)
    if chosen is None:
        return "UNSAT",None,0
    cover = [v for i,v in enumerate(vertices) if chosen >> i & 1]
    model = two_sat_model(n,background+cover)
    if model is not None:
        return "SAT",model,0
    core = cover.copy()
    for vertex in cover:
        trial = core.copy()
        trial.remove(vertex)
        if two_sat_model(n,background+trial) is None:
            core = trial
    return "OUTSIDE",None,len(core)


def lift(model, tails, rows):
    for v,(_,positive) in tails.items():
        if holds(positive,model):
            model &= ~(1 << (v-1))
        else:
            model |= 1 << (v-1)
    if not holds(rows,model):
        raise AssertionError("tail-cover lift failed")
    return model


def binary_theory(n, rows):
    """All entailed non-tautological unit and binary clauses, or None for inconsistency."""
    paths = implication_paths(n,rows)
    if paths is None:
        return None
    def literal(i):
        return -(i//2+1) if i%2 else i//2+1
    forced = [bool(paths[i^1] >> i & 1) for i in range(2*n)]
    theory = {(literal(i),) for i in range(2*n) if forced[i]}
    for i in range(2*n):
        for j in range(i):
            if j != (i^1) and (forced[i] or forced[j] or paths[i^1] >> j & 1):
                theory.add(tuple(sorted((literal(i),literal(j)))))
    return theory


def common_binary_closure(n, background, vertices, neighbors):
    """Learn shared binary consequences of the two branches of each edge."""
    rows = list(background)
    rounds = 0
    while True:
        base = binary_theory(n,rows)
        if base is None:
            return None,rounds
        branches = [binary_theory(n,rows+[v]) for v in vertices]
        learned = set()
        for i,mask in enumerate(neighbors):
            for j in range(i):
                if not mask >> j & 1:
                    continue
                a,b = branches[i],branches[j]
                if a is None and b is None:
                    return None,rounds
                common = b if a is None else a if b is None else a & b
                learned.update(common-base)
        if not learned:
            return rows,rounds
        rows.extend(sorted(learned))
        rounds += 1


def solve_covers(n, clauses, *, limit=None):
    """Default polynomial clock. limit overrides it for research comparisons."""
    if limit is not None and limit < 0:
        raise ValueError("negative cover limit")
    rows = normalize(n,clauses)
    background, vertices, neighbors, tails = tail_graph(n,rows)
    stats = {"pivots":len(tails), "vertices":len(vertices),
             "edges":sum(v.bit_count() for v in neighbors)//2, "tested":0}
    if two_sat_model(n,background) is None:
        return "UNSAT",None,stats
    status,model,core_size = pairwise_attempt(n,background,vertices,neighbors)
    stats.update(pairwise=status,core_size=core_size)
    if status == "SAT":
        return status,lift(model,tails,rows),stats
    if status == "UNSAT":
        return status,None,stats
    background,rounds = common_binary_closure(n,background,vertices,neighbors)
    stats["binary_rounds"] = rounds
    if background is None:
        return "UNSAT",None,stats
    if limit is None:
        limit = n+len(rows)+2
    for independent in maximal_sets(neighbors):
        if stats["tested"] == limit:
            return "OUTSIDE",None,stats
        stats["tested"] += 1
        cover = [v for i,v in enumerate(vertices) if not (independent >> i & 1)]
        model = two_sat_model(n,background + cover)
        if model is None:
            continue
        return "SAT",lift(model,tails,rows),stats
    return "UNSAT",None,stats
