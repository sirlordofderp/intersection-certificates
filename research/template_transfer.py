"""Uniform occurrence wiring for a fixed unsatisfiable signed NAE template.

Inputs use one-based variable labels. The deleted triple must have been switched
to positive signs. Its deletion must make the template satisfiable.
"""


def wire_template(source_n, source, template_n, deleted, rest):
    a,b,c = deleted
    if len({a,b,c}) != 3 or not all(1 <= x <= template_n for x in deleted):
        raise ValueError("expected three distinct positive ports")
    labels = [a]*source_n
    output = []
    for x,y,z in source:
        if len({x,y,z}) != 3 or not all(1 <= v <= source_n for v in (x,y,z)):
            raise ValueError("expected a monotone three-variable source edge")
        occurrence = [x]
        for variable,port in ((y,b),(z,c)):
            ids = {a:variable}
            for i in range(1,template_n+1):
                if i != a:
                    labels.append(i)
                    ids[i] = len(labels)
            occurrence.append(ids[port])
            for row in rest:
                output.append(tuple(ids[abs(i)]*(1 if i>0 else -1) for i in row))
        output.append(tuple(occurrence))
    return labels,output
