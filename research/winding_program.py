"""Binary span programs in the mod-four to mod-eight winding transition."""
from parity_sat import lift, parity
from winding import Graph, allowed, dot, odd


def rejection_rows(g):
    """Generate (condition, augmented row) for all nontrivial simple cycles.

    A condition is a conjunction on the free mod-four bits, encoded by
    mask and desired value. The span target is bit g.r alone.
    """
    def search(path):
        i = path[-1]
        for j in g.nb[i]:
            if j == path[0] and len(path) >= 3 and path[1] < path[-1]:
                a = g.row(path + [j])
                mask = odd(a)
                z = mask
                while True:
                    u = dot(g.base, a) + 2*sum(x for k, x in enumerate(a) if z >> k & 1)
                    ok, alt = (allowed(len(path), u+d, 8) for d in (0, 4))
                    if not ok or not alt:
                        value = (0 if ok else 1 << g.r) | (mask if ok or alt else 0)
                        yield (mask, z), value
                    if not z:
                        break
                    z = (z-1) & mask
            elif len(path) < 10 and j > path[0] and j not in path:
                yield from search(path + [j])

    for start in range(g.n):
        yield from search([start])


class Program:
    """A row (a,b) is active when its index is absent from 'off'.

    The parent has a child iff the active equations a.y=b are consistent.
    The graph is fixed for every setting of the switch bits.
    """
    def __init__(self, n, equations, *, exact=False):
        self.n = n
        self.exact = exact
        self.equations = tuple(equations)
        edges, self.faces, self.loops = [], [], []
        size = 1

        def loop(length):
            nonlocal size
            word = [0, *range(size, size+length-1)]
            size += length-1
            edges.extend(zip(word, word[1:] + [0]))
            self.loops.append(word)
            return word

        anchor = loop(3)
        shared = [loop(12) for _ in range(n)]
        self.disks = []
        for a, b in self.equations:
            if not 0 <= a < 1 << n or b not in (0, 1):
                raise ValueError("expected binary row and bit")
            word = [v for i in range(n) if a >> i & 1 for v in shared[i]]
            word += anchor * (4*b)
            word += loop(6) + [0, *reversed(loop(6)[1:])]
            reserve = (a.bit_count()+b+1)//2 if exact else 0
            for _ in range(reserve):
                word += loop(12)*2
            depth = len(word)//2 + 1 if exact else 5
            self.disks.append((word, size, reserve, depth))
            prev, length = word, len(word)
            for _ in range(depth):
                nxt = list(range(size, size+length))
                size += length
                edges.extend(zip(prev, nxt))
                edges.extend(zip(nxt, nxt[1:] + nxt[:1]))
                self.faces.extend((prev[i-1], prev[i], nxt[i], nxt[i-1], prev[i-1])
                                  for i in range(length))
                prev = nxt
            edges.extend((v, size) for v in prev[::2])
            self.faces.extend((size, prev[i-2], prev[i-1], prev[i], size)
                              for i in range(0, length, 2))
            size += 1
        self.graph = Graph(size, edges)

    def totals(self, off, y):
        vals = [1] + [4*((y or 0) >> j & 1) for j in range(self.n)]
        for i, (a, b) in enumerate(self.equations):
            s = 2 if i in off else 0
            flip = y is not None and parity(a & y) != b
            if flip and not s:
                raise ValueError("unsatisfied active row")
            vals.extend([s, -s if flip else s])
            reserve = self.disks[i][2]
            if self.exact and y is not None:
                carry = ((a & y).bit_count()+b+int(flip))//2
                assert 0 <= carry <= reserve
                vals.extend([-4]*carry + [0]*(reserve-carry))
            else:
                vals.extend([0]*reserve)
        return vals

    def coordinates(self, off, y=None):
        """Canonical parent, or a child using a separating vector y."""
        mod = 4 if y is None else 8
        vals = self.totals(off, y)
        labels = {(p[0], p[1]): v for p, v in zip(self.loops, vals)}

        def step(i, j):
            return labels.get((i, j), 0) - labels.get((j, i), 0)

        for word, start, _, depth in self.disks:
            value = 0
            for k, (i, j) in enumerate(zip(word, word[1:] + word[:1])):
                length = len(word)
                for d in range(depth):
                    v = start + length*d
                    labels[v+k, v+(k+1) % length] = step(i, j)
                if k % 2 == 0:
                    labels[start+depth*length, start+(depth-1)*length+k] = value % mod
                value += step(i, j)
            assert value % mod == 0
        g = self.graph
        potential = [0] * g.n
        for i in sorted(range(g.n), key=g.depth.__getitem__):
            for j in g.nb[i]:
                if g.depth[i] < g.depth[j] and (min(i, j), max(i, j)) in g.tree:
                    potential[j] = potential[i] + step(i, j)
        return tuple((potential[i]+step(i, j)-potential[j]) % mod for i, j in g.chords)

    def coloring(self, off, y):
        """Construct an actual coloring in the specified parent for the repaired graph."""
        if not self.exact:
            raise ValueError("requires exact=True")
        colors = [0]*self.graph.n
        for p, w in zip(self.loops, self.totals(off, y)):
            plus = (len(p)+3*w)//2
            for i, v in enumerate(p):
                colors[v] = (2*min(i, plus)-i) % 3
        for word, start, _, depth in self.disks:
            heights = [0]
            for i, j in zip(word, word[1:]+word[:1]):
                step = (colors[j]-colors[i]) % 3
                assert step
                heights.append(heights[-1] + (1 if step == 1 else -1))
            if heights.pop() != 0:
                raise ArithmeticError("word failed to close")
            for _ in range(depth):
                heights = [z-1 if z > 0 else z+1 for z in heights]
                colors[start:start+len(word)] = [z % 3 for z in heights]
                start += len(word)
            assert len(set(heights[::2])) == 1
            colors[start] = (heights[0]+1) % 3
        assert tuple(v % 8 for v in self.graph.winding(colors)) == self.coordinates(off, y)
        return tuple(colors)

    def necessary(self, parent):
        """Test square and base-loop equations on actual graph chords."""
        g = self.graph
        rows = []
        for w in self.faces + [p+[0] for p in self.loops]:
            a = g.row(w)
            v = dot(a, parent)
            ok, alt = (allowed(len(w)-1, v+d, 8) for d in (0, 4))
            if not (ok or alt):
                return False
            if not (ok and alt):
                rows.append((odd(a), int(alt)))
        return lift(rows) is not None
