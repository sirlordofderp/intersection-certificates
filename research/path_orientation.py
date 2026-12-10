"""Graph 3-colourability as signed NAE triples with an explicit vector solution."""


def fixed_host():
    # Mycielski's graph on C5: originals 0..4, clones 5..9, apex 10.
    cycle = [(i,(i+1)%5) for i in range(5)]
    edges = cycle + [(5+i,j) for i,j in cycle] + [(i,5+j) for i,j in cycle]
    edges += [(5+i,10) for i in range(5)]
    return sorted(tuple(sorted(e)) for e in edges)


def expand_edges(n, edges):
    """Replace each directed presentation of an undirected edge by an equality gadget and edge."""
    a,b = 10,5
    host = fixed_host()
    labeling = [a]*n
    new_edges = []
    for u,v in edges:
        embed = {a:u}
        for t in range(11):
            if t!=a:
                embed[t] = len(labeling)
                labeling.append(t)
        new_edges.extend((embed[i],embed[j]) for i,j in host if (i,j)!=(b,a))
        new_edges.append((embed[b],v))
    return labeling,sorted(tuple(sorted(e)) for e in new_edges)


def path_triples(edges):
    """Each unoriented simple three-edge path contributes a complementary pair."""
    nbr = {}
    for i,(u,v) in enumerate(edges,1):
        nbr.setdefault(u,[]).append((v,i))
        nbr.setdefault(v,[]).append((u,-i))
    triples = []
    for mid,(b,c) in enumerate(edges,1):
        for a,ba in nbr[b]:
            for d,cd in nbr[c]:
                if len({a,b,c,d})==4:
                    triples.append((-ba,mid,cd))
    return triples


def signed_formula(triples):
    return [clause for row in triples for clause in (row,tuple(-v for v in row))]
