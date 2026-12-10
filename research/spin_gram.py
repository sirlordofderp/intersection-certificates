"""Exact Gram bounds and boundary-witness recovery for paired signed triples."""
from fractions import Fraction
from itertools import product

from local_selector import holds, implication_paths, normalize, two_sat_model
from tail_cover import lift, tail_graph


def quotient(n, background, rows):
    paths = implication_paths(n, background)
    if paths is None:
        return None, []
    aliases = []
    for i in range(0, 2*n, 2):
        if paths[i ^ 1] >> i & 1:
            aliases.append(True)
        elif paths[i] >> (i ^ 1) & 1:
            aliases.append(False)
        else:
            j = next(j for j in range(i+1) if paths[i] >> j & 1 and paths[j] >> i & 1)
            aliases.append((j//2+1) * (-1 if j%2 else 1))
    reduced = set()
    for row in rows:
        mapped = set()
        for k in row:
            v = aliases[abs(k)-1]
            if isinstance(v, bool):
                if v == (k>0):
                    break
            else:
                mapped.add(v if k>0 else -v)
        else:
            if not any(-v in mapped for v in mapped):
                reduced.add(tuple(sorted(mapped)))
    return sorted(reduced), aliases


def paired_components(rows):
    keys = {r for r in rows if len(r)==3}
    triples = []
    by_var = {}
    for row in sorted(keys):
        opposite = tuple(sorted(-v for v in row))
        if opposite not in keys or row >= opposite:
            continue
        for v in row:
            by_var.setdefault(abs(v), []).append(len(triples))
        triples.append(row)
    seen = set()
    for j in range(len(triples)):
        if j in seen:
            continue
        stack = [j]
        seen.add(j)
        component = []
        scanned = set()
        while stack:
            k = stack.pop()
            component.append(triples[k])
            for lit in triples[k]:
                v = abs(lit)
                if v not in scanned:
                    scanned.add(v)
                    for neighbor in by_var[v]:
                        if neighbor not in seen:
                            seen.add(neighbor)
                            stack.append(neighbor)
        yield sorted(scanned), component


def gram_gap(variables, triples):
    index = {v:i for i,v in enumerate(variables)}
    n = len(variables)
    matrix = [[0]*n for _ in range(n)]
    for row in triples:
        for a in row:
            for b in row:
                matrix[index[abs(a)]][index[abs(b)]] += n if (a>0)==(b>0) else -n
    for i in range(n):
        matrix[i][i] -= len(triples)
    return matrix


def psd_echelon(matrix):
    """Exact symmetric elimination; record triangular kernel equations at positive pivots."""
    a = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    free = []
    for i,row in enumerate(a):
        diagonal = row[i]
        if diagonal < 0 or (not diagonal and any(row[i+1:])):
            return None
        if not diagonal:
            free.append(i)
            continue
        equation = [v/diagonal for v in row[i+1:]]
        pivots.append((i,equation))
        for j in range(i+1,len(a)):
            factor = a[j][i]
            if factor:
                for k in range(j,len(a)):
                    a[j][k] -= factor*equation[k-i-1]
                    a[k][j] = a[j][k]
    return pivots,free


def kernel_signs(n, pivots, free):
    for signs in product((-1,1),repeat=len(free)):
        x = [0]*n
        for i,v in zip(free,signs):
            x[i] = v
        for i,row in reversed(pivots):
            x[i] = -sum(a*b for a,b in zip(row,x[i+1:]))
            if abs(x[i]) != 1:
                break
        else:
            yield x


def binary_extension(n, rows, pins):
    residual = []
    units = [(v if value else -v,) for v,value in pins.items()]
    for row in rows:
        if any(abs(k) in pins and pins[abs(k)] == (k>0) for k in row):
            continue
        reduced = tuple(k for k in row if abs(k) not in pins)
        if not reduced:
            return "UNSAT",None
        residual.append(reduced)
    if any(len(r)>2 for r in residual):
        return "OUTSIDE",None
    x = two_sat_model(n, residual+units)
    return ("UNSAT",None) if x is None else ("SAT",x)


def solve_view(n, rows):
    status,model = binary_extension(n,rows,{})
    if status != "OUTSIDE":
        return status,model,{"method":"binary"}
    for variables,triples in paired_components(rows):
        echelon = psd_echelon(gram_gap(variables,triples))
        if echelon is None:
            continue
        pivots,free = echelon
        info = {"variables":len(variables),"pairs":len(triples),"nullity":len(free)}
        if not free:
            return "UNSAT",None,dict(info,method="strict Gram bound")
        if len(free) > (n+len(rows)+2).bit_length()-1:
            continue
        unresolved = False
        for signs in kernel_signs(len(variables),pivots,free):
            pins = {v:s>0 for v,s in zip(variables,signs)}
            status,model = binary_extension(n,rows,pins)
            if status=="SAT":
                return status,model,dict(info,method="kernel witness")
            unresolved |= status=="OUTSIDE"
        if not unresolved:
            return "UNSAT",None,dict(info,method="kernel exhausted")
    return "OUTSIDE",None,{"method":"inconclusive"}


def solve_spins(n, clauses):
    """Standalone signed 3-CNF attempt; all accepted assignments are checked on input."""
    original = normalize(n,clauses)
    for projected in (False,True):
        if projected:
            base,verts,neighbors,tails = tail_graph(n,original)
            rows = base + [verts[i]+verts[j] for i,mask in enumerate(neighbors)
                           for j in range(i) if mask>>j & 1]
        else:
            rows = original
            base = [r for r in rows if len(r)<=2]
            tails = {}
        reduced,aliases = quotient(n,base,rows)
        if reduced is None:
            return "UNSAT",None,{"projected":projected,"method":"inconsistent background"}
        status,x,info = solve_view(n,reduced)
        info["projected"] = projected
        if status=="UNSAT":
            return status,None,info
        if status=="SAT":
            model = 0
            for i,v in enumerate(aliases):
                bit = v if isinstance(v,bool) else holds([(v,)],x)
                model |= int(bit) << i
            return status,lift(model,tails,original),info
    return status,None,info
