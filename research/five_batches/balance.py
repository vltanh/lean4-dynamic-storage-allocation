"""Convert any violating threshold profile into a better repeating group.

This module does arithmetic only. A caller must separately prove that the
input profile (width, unit threshold, pair threshold, triple threshold) works.
"""
from allocator import types

REGIONS = ('D', 'J', 'L')
WIDTHS = tuple(types[key][0] for key in REGIONS)
# Column j lists the three service guarantees of region j.
A = tuple(tuple(types[key][k] for key in REGIONS) for k in (1, 2, 3))
B = ((-12, 104, -84), (32, -86, 60), (-22, 13, 10))
WEIGHTS = (70, 63, 162)
GROUP = (8, 6, 1)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(matrix, x):
    return tuple(dot(row, x) for row in matrix)


def balance(width, thresholds):
    """Return (budget, arena, counts of D,J,L) with 164 input copies."""
    if len(thresholds) != 3 or any(type(t) is not int or t < 0 for t in (width, *thresholds)):
        raise ValueError("Expected a width and three nonnegative integer thresholds")
    delta = dot(WEIGHTS, thresholds) - 164*width
    if delta <= 0:
        raise ValueError("The proposed thresholds do not violate the inequality")
    y = mul(B, thresholds)
    q = max(1, max(-(-s // t) for s, t in zip(y, GROUP)))
    counts = tuple(q*t-s for s, t in zip(y, GROUP))
    arena = 164*width + dot(WIDTHS, counts)
    assert min(counts) >= 0 and arena == 295*q - delta
    assert all(u + 164*v == 164*q for u, v in zip(mul(A, counts), thresholds))
    return 164*q, arena, counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert mul(A, GROUP) == (164,)*3 and dot(WIDTHS, GROUP) == 295
    for i, column in enumerate(zip(*B)):
        assert mul(A, column) == tuple(164*int(i == j) for j in range(3))
        assert dot(WIDTHS, column) == WEIGHTS[i]
    for i, column in enumerate(zip(*A)):
        assert dot(WEIGHTS, column) == 164*WIDTHS[i]
    print("Verified the integer identities for the all-width equivalence")
