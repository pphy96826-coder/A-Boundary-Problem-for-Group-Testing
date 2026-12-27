"""Independently replay the finite cases of the short-tree inequality.

Only the Python standard library is used. A False result would mean that
the argument is inconclusive, never that a testing tree has been found.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(maxsize=None)
def parity(n, d):
    """Pascal's identity applied to the same-parity binomial sum."""
    if n == 0:
        return int(d % 2 == 0)
    return sum(comb(n - 1, i) for i in range(d + 1))


@lru_cache(maxsize=None)
def mass(n, d, sizes):
    """Inclusion-exclusion for disjoint positive sets."""
    assert n >= sum(sizes)
    return sum(
        (-1) ** k * parity(n - sum(missed), d)
        for k in range(len(sizes) + 1)
        for missed in combinations(sizes, k)
    )


def check(origin, depth, n, d, m, h):
    """Can we exclude height h for n items with m positive triples?"""
    if d >= n:
        return False
    if (m == 0 and n < origin and n <= 4 * d + 2 and h + 2 <= n
            and 2 * n + 8 * d > 5 * h + 8):
        return True
    total = mass(n, d, (3,) * m)
    if total > 2**h:
        return True
    if not depth or not d or h < 2 or m > 3 or n < 3 * m + 4:
        return False
    half = 2 ** (h - 1)
    # Test two marked items or any three items including a marked one.
    for profile in product(range(4), repeat=m):
        if sum(profile) == 3 * m - 2 and total - mass(n - 2, d, profile) <= half:
            return False
        if sum(profile) < 3 * m and total - mass(n - 3, d, profile) <= half:
            return False

    def child(*args):
        return check(origin, depth - 1, *args)

    # One marked item among at most two. Compress the remaining pair.
    if m and not child(n - 3, d - 1, m - 1, h - 2):
        return False
    # At most two free items. Take the negative answer.
    if not child(n - 2, d, m, h - 1):
        return False
    # At least three free items. First try a positive triple.
    if child(n, d, m + 1, h - 1):
        return True
    # Otherwise exclude larger tests, then take a negative triple.
    return (total - mass(n - 4, d, (3,) * m) > half
            and child(n - 3, d, m, h - 1))


def main():
    assert 2 ** (16 * 47) < 2**9 * comb(188, 47) ** 5
    assert (4 * 65 * 66 * 67) ** 5 > 2**16 * (49 * 50 * 51) ** 5
    assert 33**5 > 2**2 * 25**5
    depths = Counter()
    for d, t in product(range(1, 47), range(3)):
        n = 4 * d + t
        h = (16 * d + 2 * t - 9) // 5
        for depth in range(9):
            if check(n, depth, n, d, 0, h):
                depths[depth] += 1
                break
        else:
            raise ValueError(f"Could not exclude {(n, d, h)}")
    print("Verified cases", sum(depths.values()))
    print("Least sufficient recursion depths", sorted(depths.items()))


if __name__ == "__main__":
    main()
