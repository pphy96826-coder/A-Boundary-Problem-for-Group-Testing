"""Independent arithmetic and small-graph checks for lineargap.tex.

No decision tree is enumerated. Only Python's standard library is needed.
"""

from itertools import combinations, product
from math import isqrt


def c(u):
    return u * (u - 1) // 2


def balanced(v, m):
    q, r = divmod(v, m)
    return m * c(q) + r * q


def squares():
    # Each side has degree at most two in each variable. Three distinct
    # input values per coordinate determine the polynomial identity.
    for s, t, p, z in product(range(3), repeat=4):
        twice_w = 4 * c(s - z) + 8 * c(t - p) + 2 * s * s - s * t
        poly = 31 * z * z + 23 * z - 16 * z * p - 2 * p * p - 10 * p - 44
        sq = 63 * (8 * s - 4 * z - 2 - t) ** 2 + (63 * t - 64 * p - 4 * z - 34) ** 2
        assert 16 * 63 * twice_w == 32 * poly + sq


def marked_peeling():
    count = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            neighbors = [set() for _ in range(n)]
            for k, (i, j) in enumerate(pairs):
                if mask >> k & 1:
                    neighbors[i].add(j)
                    neighbors[j].add(i)
            for mark in product((0, 1), repeat=n):
                alive, pivots, price = set(range(n)), set(), 0
                while alive:
                    v = min(alive, key=lambda i: (len(neighbors[i] & alive) + mark[i], i))
                    block = (neighbors[v] & alive) | {v}
                    missing = sum(j not in neighbors[i] for i, j in combinations(block, 2))
                    price += c(len(block) + mark[v]) + missing
                    assert pivots.isdisjoint(neighbors[v])
                    pivots.add(v)
                    alive -= block
                assert price <= mask.bit_count() + sum(mark)
                count += 1
    return count


def gap_start(q):
    return q * q + 3 * q // 2 + 1


def lower():
    for g in range(3, 100_001):
        q = isqrt(g)
        while gap_start(q) > g:
            q -= 1
        assert 1 <= q and gap_start(q) <= g < gap_start(q + 1)
        d = q * g + 1
        assert d <= (q + 1) * (g - 1)
        ell = g // 2 - 1
        t = 2 * d + balanced(d, g - 1)
        r = 2 * d + ell + balanced(d - 1, g)
        assert 2 * (r - t) == 2 * ell - q * (q + 3)
        numerator = 13 * q * q - 33 * q - 36 - 126 * max(0, t - r) - 252 * max(0, r - t)
        guarantee = 13 * g - 147 * q - 200
        assert numerator >= guarantee
        if g >= 16_384:
            assert 32 * guarantee >= 378 * g
        if g == 16_384:
            assert (q, d, (guarantee + 377) // 378) == (127, 2_080_769, 514)


def upper():
    intervals = 0
    for g in range(5, 4097):
        ell = g // 2 - 1
        r, t = isqrt(ell), isqrt(4 * ell)
        j = (isqrt(9 + 8 * ell) - 3) // 2
        assert j * (j + 3) <= 2 * ell < (j + 1) * (j + 4)
        e = ell - t * t // 4
        assert 0 <= e <= r
        for p in range(r - 1, t):
            # The corrections to their common supporting line are
            # constant on each whole interval. Check both endpoints.
            lo = max(r * g - 1, (g - 2) * p + t + 1)
            hi = min(t * (g - 1), (g - 2) * (p + 1) + t)
            if lo > hi:
                continue
            for d in (lo, hi):
                a = c(t) + balanced(d - t, g - 2)
                b = ell + balanced(t, 2) + balanced(d - t - 1, g - 2)
                tp = p * d - (g - 1) * c(p + 1)
                rp = ell + p * (d - 1) - g * c(p + 1)
                assert a == tp + c(t - p)
                assert b == rp + (t - 2 * p - 1) ** 2 // 4
                assert a - b == p - e
                assert max(a, b) - max(tp, rp) <= max(r, c(t - j))
            intervals += 1
    return intervals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without the Python -O option so all assertions are active.")
    squares()
    print("Square identity verified on the interpolation grid.")
    print("Marked graph instances checked:", marked_peeling())
    lower()
    print("Lower bound arithmetic checked for 3 <= g <= 100000.")
    print("Upper bound intervals checked:", upper())
