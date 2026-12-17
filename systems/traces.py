"""Self-contained replay workloads. IDs name allocations and are reusable."""
from collections import deque
import random


def ff_bound(m):
    u = m//9
    return m + 4*u + 3*((m - ((m+2)//3) - 2*u)//3)


def witness(m):
    """Object IDs are assigned by allocation order. Page 23 gives the proof."""
    u = m//9
    prefix = m-3*u
    # First-fit fills [0,m). Expose exactly 4u isolated holes.
    for i in range(m):
        yield 1, i
    retained = []
    for i in range(m):
        if i < prefix:
            keep = i < prefix-6*u or (prefix-i)%2 == 1
        else:
            keep = (i-prefix)%3 != 0
        if not keep:
            yield -1, i
        else:
            retained.append(i)
    for j in range(2*u):
        yield 2, m+j
    for j in range(0, 2*u, 2):
        yield -2, m+j
    for i in retained:
        if i < prefix or (i-prefix)%3 != 2:
            yield -1, i
    # Refill the prefix and thin from its right endpoint.
    base = m+2*u
    for i in range(prefix):
        yield 1, base+i
    for i in range(prefix):
        if (prefix-i)%3 != 1:
            yield -1, base+i
    triples = (m-((m+2)//3)-2*u)//3
    for i in range(triples):
        yield 3, base+prefix+i
    # Drain so that each subsequent timed replay starts empty.
    for i in range(prefix+2, m, 3):
        yield -1, i
    for j in range(1, 2*u, 2):
        yield -2, m+j
    for i in range((prefix-1)%3, prefix, 3):
        yield -1, base+i
    for i in range(triples):
        yield -3, base+prefix+i


def churn(m, fifo=False, seed=8713, count=50000):
    """Fill to M. Drain to at most 90%, refill to M and repeat."""
    rng = random.Random(seed)
    queue = deque() if fifo else []
    volume = 0
    for i in range(count):
        draining = volume == m
        while draining and 10*volume > 9*m:
            if fifo:
                k, j = queue.popleft()
            else:
                pos = rng.randrange(len(queue))
                k, j = queue[pos]
                queue[pos] = queue[-1]
                queue.pop()
            volume -= k
            yield -k, j
        k = rng.randint(1, min(3, m-volume))
        volume += k
        queue.append((k,i))
        yield k, i
    for k, i in queue:
        yield -k, i


def pack(events):
    return ''.join(f'{k} {i}\n' for k,i in events).encode('ascii')


def first_fit(data):
    """Independent bytewise oracle. Compute peak and first-fit minimum for this trace."""
    volume = high = peak = 0
    live = {}
    mem = bytearray()
    for line in data.splitlines():
        k, i = map(int, line.split())
        volume += k
        peak = max(volume, peak)
        if k > 0:
            assert i not in live and 1 <= k <= 3
            if len(mem) < high+k:
                mem.extend(bytes(max(1024, high+k-len(mem))))
            a = mem.find(bytes(k))
            assert a >= 0
            high = max(high, a+k)
            mem[a:a+k] = b'X'*k
            live[i] = a, k
        else:
            a, b = live.pop(i)
            assert b == -k
            mem[a:a+b] = bytes(b)
    assert not live and not volume
    return peak, high
