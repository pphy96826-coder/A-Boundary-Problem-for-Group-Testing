"""Finite cross-checks for the fixed-pair bounds. Python 3.10 or newer."""
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")


def balanced(s, m):
    q, r = divmod(s, m)
    return (m - r) * comb(q, 2) + r * comb(q + 1, 2)


def bounds(n, d):
    """Return (lower, best grouping bound) for g >= 4."""
    g = n - d
    if not (1 <= d < n and g >= 4):
        raise ValueError("Need d >= 1 and at least four good items")
    ell = g // 2 - 1
    low = max(balanced(d, g - 1), ell + balanced(d - 1, g))
    high = min(
        max(comb(t, 2) + balanced(d - t, g - 2),
            ell + balanced(t, 2) + balanced(d - t - 1, g - 2))
        for t in range(d)
    )
    # Proposition 5.4. Compare with both extremal balanced partitions.
    q, r = divmod(d, g - 1)
    x, z = q + (r >= 1), q + (r >= 2)
    q, r = divmod(d - 1, g)
    a, b, c = (q + (j >= g - r) for j in range(3))
    first = ell <= x * x // 4 + max(z - 1, 0)
    second = a * b + c <= ell
    assert (low == high) == (first or second)
    assert high == sorted_group_bound(d, g)
    return 2 * d + low, 2 * d + high


def sorted_group_bound(d, g):
    """Cross-check by fixing the smallest two and the largest entry."""
    ell = g // 2 - 1
    costs = []
    for a in range(d // g + 1):
        for b in range(a, (d - a) // (g - 1) + 1):
            for c in range((d + g - 1) // g, d - a - (g - 2) * b + 1):
                t = d - a - b - c
                if b <= c and (g - 3) * b <= t <= (g - 3) * c:
                    w = sum(comb(x, 2) for x in (a, b, c)) + balanced(t, g - 3)
                    costs.append(w + max(a * b, ell - c + 1))
    return min(costs)


def solve_11_4(test):
    """Return the identified defective set using only an exact-pair oracle."""
    pool = list(reversed(range(11)))
    positive = []
    for _ in range(4):
        a, b = pool.pop(), pool.pop()
        if test(a, b):
            positive.append((a, b))
        else:
            pad = a
            break
    else:
        pad = pool.pop()  # Four positives force every unused item to be good.
        return {a if test(a, pad) else b for a, b in positive}

    bad = set()
    for a, b in positive:
        if test(a, pad):
            bad.add(a)
            pool.append(b)
        else:
            bad.add(b)
            pool.append(a)  # This known good is still a legal population item.
    while 0 < 4 - len(bad) < len(pool):
        left = 4 - len(bad)
        a = pool.pop()
        if len(pool) + 1 <= 3 * left:
            if test(a, pad):
                bad.add(a)
            continue
        b = pool.pop()
        if test(a, b):
            if test(a, pad):
                bad.add(a)
                pool.append(b)
            else:
                bad.add(b)
                pool.append(a)
    if len(bad) < 4:
        bad.update(pool)
    return bad


def check_example():
    heights = []
    for x in combinations(range(11), 4):
        target = set(x)
        history = []

        def oracle(a, b):
            assert 0 <= a < 11 and 0 <= b < 11 and a != b
            history.append((a, b))
            return a in target or b in target

        assert solve_11_4(oracle) == target
        heights.append(len(history))
    assert (len(heights), max(heights)) == (330, 10)
    print("PASS. All 330 inputs at (11,4), worst-case height 10.")


def check_ranges():
    first_gap = None
    checked = 0
    for n in range(5, 81):
        for d in range(1, n - 3):
            g = n - d
            low, high = bounds(n, d)
            assert low <= high
            if (d <= 2 * g or d > (g - 1) * (g // 2 - 1)
                    or g <= 11 or 14 <= g <= 17 or n <= 36):
                assert low == high
            if low != high and first_gap is None:
                first_gap = (n, d, low, high)
            checked += 1
    assert first_gap == (37, 25, 67, 68)
    print(f"PASS. Checked {checked} pairs of parameters up to 80 items.")
    print("First gap between the two formulas at (37,25), bounds 67 and 68.")


if __name__ == "__main__":
    check_example()
    check_ranges()
