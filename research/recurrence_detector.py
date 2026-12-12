"""Weighted Boolean witness certificates. Standard library, no recurrence oracle."""
from fractions import Fraction
from math import isqrt

def check_primes(ps):
    # Intended for polynomial magnitudes. For binary large primes use a primality test.
    if len(ps)!=len(set(ps)) or any(p<3 or p%2==0 or any(p%d==0 for d in range(3,isqrt(p)+1,2)) for p in ps):
        raise ValueError("distinct odd primes required")

def masks(ps, budget):
    """Downward closed family of masks of price at most budget."""
    check_primes(ps)
    if budget < 1:
        return []
    out = [(0,1)]
    for i,p in enumerate(ps):
        out += [(s | 1<<i,w*(p-1)) for s,w in out if w*(p-1)<=budget]
    return sorted(out,key=lambda t:t[1])

def hits(ps, r, center=0):
    """Guaranteed under the recurring nonzero promise of order at most r."""
    return (center ^ s for s,_ in masks(ps,r*r))

def flats_from_cnf(clauses):
    """Return a list of failure flats. Each (mask,b) asks for parity b."""
    return [[(1<<(abs(lit)-1), int(lit<0)) for lit in clause] for clause in clauses]

def satisfies(flats,x):
    return all(any((x&m).bit_count()%2!=b for m,b in flat) for flat in flats)

def reduce_row(m,b,basis):
    for i in sorted(basis,reverse=True):
        if (m>>i)&1:
            u,v=basis[i]
            m,b=m^u,b^v
    return m,b

def constraints(flats, cols):
    """Walsh restriction to each flat, grouping equal characters up to sign."""
    for flat in flats:
        basis={}
        for mask,bit in flat:
            mask,bit=reduce_row(mask,bit,basis)
            if not mask and bit:
                break
            if mask:
                basis[mask.bit_length()-1]=mask,bit
        else:
            groups={}
            for j,m in enumerate(cols):
                t,b=reduce_row(m,0,basis)
                groups.setdefault(t,{})[j]=1-2*b
            yield from groups.values()

def kernel(rows,n):
    """One exact rational null vector, or None if the matrix has full column rank."""
    basis={}
    for raw in rows:
        row={j:Fraction(c) for j,c in raw.items() if c}
        while row:
            j=min(row)
            if j not in basis:
                basis[j]={k:a/row[j] for k,a in row.items()}
                break
            scale=row[j]
            for k,v in basis[j].items():
                a=row.get(k,0)-scale*v
                if a:
                    row[k]=a
                else:
                    row.pop(k,None)
    if len(basis)==n:
        return None
    x=[Fraction(0)]*n
    x[next(j for j in range(n) if j not in basis)]=Fraction(1)
    for j,row in sorted(basis.items(),reverse=True):
        x[j]=-sum(a*x[k] for k,a in row.items() if k!=j)
    return x

def certificate(ps, budget, flats):
    cols=[s for s,_ in masks(ps,budget)]
    vec=kernel(constraints(flats,cols),len(cols))
    return None if vec is None else {s:c for s,c in zip(cols,vec) if c}

def value(coeffs,x):
    return sum(c*(-1 if (m&x).bit_count()%2 else 1) for m,c in coeffs.items())

def recover(ps,budget,coeffs,center=0):
    return next(center^s for s,_ in masks(ps,budget) if value(coeffs,center^s))
