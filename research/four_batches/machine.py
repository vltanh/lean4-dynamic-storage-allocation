"""Exact integer construction of the score machine. No input files required."""

def graph(start, alphabet, step, terminal):
    states = [start]
    ids = {start: 0}
    A, end = [], []
    for q in states:
        row = []
        for k in range(alphabet):
            u, w = step(q, k)
            if u not in ids:
                ids[u] = len(states)
                states.append(u)
            row.append((ids[u], w))
        A.append(row)
        end.append(terminal(q))
    assert end[0] == 0
    # Move the final weight to the edges and identify equivalent states.
    part = [0]*len(A)
    while True:
        table = {}
        new = []
        for i, row in enumerate(A):
            r = tuple((part[j], w + end[j] - end[i]) for j, w in row)
            new.append(table.setdefault(r, len(table)))
        if part == new:
            return list(table)
        part = new

def waste():
    def step(a, b):
        if b:
            v = [max(a[(b+j)%3], j) for j in range(3)]
        else:
            v = [a[1], a[2], a[0]]
        return tuple(x-v[0] for x in v), 4*v[0]-b
    return graph((0, 1, 2), 4, step, lambda q: 0)

def differences(A):
    # Upper bound on the difference for every common continuation.
    n = len(A)
    D = [[0]*n for _ in A]
    for step in range(n*n+1):
        changed = False
        for i, a in enumerate(A):
            for j, b in enumerate(A):
                for (u, x), (v, y) in zip(a, b):
                    z = x-y+D[u][v]
                    if D[i][j] < z:
                        D[i][j] = z
                        changed = True
        if not changed:
            return D
    raise RuntimeError('unbounded difference')

def optimize(A, fill):
    n = len(A)
    D = differences(A)
    # Maxima are obtained by minimizing the negative.
    sign = 1 if fill else -1
    def choices(i, b):
        if fill:
            if i >= n:
                if b == 0:
                    yield i-n, 0
                return
            yield A[i][b]
            if b == 0:
                j, x = A[i][2]
                yield j+n, x
        else:
            j, x = A[i][b]
            yield j, -x
            j, x = i, 0
            for _ in range(max(1, b)):
                j, y = A[j][0]
                x += y
            yield j, -x

    def step(q, b):
        r = {}
        for i, w in q:
            for j, x in choices(i, b):
                r[j] = min(r.get(j, w+x), w+x)
        keep = {}
        for j, w in sorted(r.items(), key=lambda pair: pair[1]):
            for i, z in keep.items():
                if i//n != j//n:
                    continue
                delta = D[i%n][j%n] if fill else D[j][i]
                if z+delta <= w:
                    break
            else:
                keep[j] = w
        m = min(keep.values())
        return tuple(sorted((j, w-m) for j, w in keep.items())), sign*m

    return graph(((0, 0),), 3, step,
                 lambda q: sign*min(w for i, w in q if i < n))

def machine():
    W = waste()
    P = optimize(W, True)
    F = optimize(P, False)
    assert (len(W), len(P), len(F)) == (9, 41, 481)
    return F

def columns():
    F = machine()
    pending = sorted({row[2][0] for row in F})
    arcs = []
    for row in F:
        a, b, c = [(j, 2*w-k) for k, (j, w) in enumerate(row)]
        arcs.append((*a, *b, len(F)+pending.index(c[0]), c[1]))
    return arcs, pending

if __name__ == '__main__':
    arcs, pending = columns()
    print(len(arcs), len(pending))
    for row in arcs:
        print(*row)
    print(*pending)
    print(1, 0, 0, 0, 2)
