#!/usr/bin/env python3
"""Integer checks for Two defectives and four large tests in adaptive group testing.

Run with Python 3.9+ and no dependencies.  The direct formula is compared with
a search over the inequalities before their elimination.  We check arithmetic,
not decision-tree optimality, a threshold for the theorem, or a Lean proof.
"""
from functools import lru_cache
from itertools import product
from math import gcd

DEN = 457
STEP = 72
PERIOD = 5484
RISE = 864


def check(value, detail):
    if not value:
        raise AssertionError(detail)


def ceil_div(n, d):
    return -((-n) // d)


def direct(n):
    """The closed formula only. Return the height and the correction bit."""
    h = ceil_div(72 * n + 1976, 457)
    e = 457 * h - 72 * n - 1976
    c, k = divmod(8 * h - 34 - n, 3)
    eta = ((13 * h - 56) // 3 + c // 2) % 2
    threshold = (2, 0, 3) if c % 2 else (4 + eta, 4 - eta, 3)
    extra = int(e // 3 - 5 * (e % 3) < threshold[k])
    return h + extra, extra


def necessary(u, v_plus_twice_w, c, total):
    """Three-center obstructions, without the table of final thresholds."""
    if u < 5 or v_plus_twice_w < 15:
        return False
    if u == 6 and c % 2 == 0 and v_plus_twice_w < 17:
        return False
    if u == 5:
        if v_plus_twice_w < 20:
            return False
        if c % 2 == 0 and v_plus_twice_w == 20 and total % 2:
            return False
    return True


def terminal(u, v, w, odd, singleton, odd_later_sum):
    """Try the two terminal branches through their e_i and f_i slacks."""
    for e1, e2, e3 in product(range(-int(singleton), 3), range(3), range(3)):
        if (e1 <= 0) + (e2 == 0) + (e3 == 0) > 1:
            continue
        if e1 < 0 and e2 == 1 and e3 == 1 and not odd_later_sum:
            continue
        f1, f2, f3 = u - 4 - e1, v - 4 - e2, w - 4 - e3
        if f1 >= 2 and f2 >= 2 and f3 >= 0:
            return True
        if f1 == 1 and odd and f2 >= 3 and f3 >= 1:
            return True
    return False


@lru_cache(maxsize=None)
def sufficient(u, v, w, odd_c, odd_total):
    """Immediate large test or the two preliminary mixed-test constructions."""
    if terminal(u, v, w, odd_c, False, odd_total):
        return True
    if odd_c and u == 6:  # The first center disappears.
        return v >= 7 and w >= 4
    if not odd_c and u == 5:  # First size one, second size reduced by one.
        return terminal(u - 1, v, w, True, True, not odd_total)
    return False


def check_three_center_constants():
    cases = 0
    for u, odd_c, odd_total, score in product(
            range(5, 12), (0, 1), (0, 1), range(1, 41)):
        necessary_result = necessary(u, score, odd_c, odd_total)
        sufficient_result = any(
            sufficient(u, score - 2 * w, w, odd_c, odd_total)
            for w in range(1, score // 2 + 1))
        check(necessary_result == sufficient_result,
              ('three centers', u, odd_c, odd_total, score))
        cases += 1
    return cases


def branches(n, h, s, c, b):
    """Search the third query and compare the lower and upper conditions.

    s is the first mark.  c and b are the overlap and fresh size in the
    second query.  The third uses p,q in the two differences and r-p-q
    elsewhere.  None of the final D,E,m_0,m_1 threshold rules are used.
    """
    t = h - 2
    j = t - 1
    a = s - c
    # H_1 after the negative third answer, and U >= 5 on its positive side.
    for r in range(n + c - 4 * j + 5, 4 * j - 2 * c - 5 + 1):
        u = 4 * j - r - 2 * c
        # The negative universal graph must satisfy both integer inequalities.
        strict = int(n - r + c == 4 * j - 5)
        lo = ceil_div(2 * a + 2 * b + 3 * c - 6 * j + 8 + strict, 2)
        # Bound p+q using V+2W >= 15.  This includes all slack above lo.
        hi = (12 * j - 2 * a - b - 6 * c - 15) // 4
        for total in range(lo, hi + 1):
            score = 12 * j - 2 * a - b - 6 * c - 4 * total
            if not necessary(u, score, c, total):
                continue
            # Choose W and recover p,q.  Verify both terminal constructions.
            for w in range(1, score // 2 + 1):
                p = w - 4 * j + a + 2 * c + 2 * total
                q = total - p
                v = 4 * j - b - 2 * c - 2 * p
                if not (0 < p < a and 0 < q < b and 0 < r-total < n-s-b):
                    continue
                check(v + 2 * w == score, ('slack substitution', n, h, p, q))
                if sufficient(u, v, w, c % 2, total % 2):
                    check(2*(a-p) + 2*(b-q) + 3*c <= 6*j-8-strict,
                          ('negative branch', n, h, p, q))
                    return True
            raise AssertionError(('unmatched necessary inequalities', n, h, s, c, b, r, total))
    return False


def raw_trial(n, h):
    """Search possible first two queries in the integer inequalities.

    The proof removes preliminary small questions.  For the remaining query
    sizes use only the three-pool capacity, the marked-set bound, the
    inequality U >= 5 and the universal coarse bound V+2W >= 15.
    """
    t = h - 2
    s = n - (13 * (h - 1) - 43) // 3
    # First candidate satisfies the uncorrected intersection constraint.
    cmax = (8 * t - n - 18) // 3
    while s <= n:
        c = min(s, cmax)
        while c > 0:
            a = s - c
            b0 = n + 2 * a - c - 7 * t + 16
            b1 = (24 * t - 6 * a - 12 * c - 55) // 5
            if b0 > b1:
                break  # Decreasing c makes this gap worse.
            for b in range(b0, min(b1, n-s) + 1):
                if branches(n, h, s, c, b):
                    return True
            c -= 1
        if c == cmax:
            break  # Increasing the first mark makes the same gap worse.
        s += 1
    return False


def main():
    check(gcd(DEN, STEP) == 1 and DEN * RISE == STEP * PERIOD, 'slope')
    cases = check_three_center_constants()
    # Large representatives keep the arithmetic in its limiting regime.
    # No assertion is made that the theorem already holds at this size.
    base = 1000 * PERIOD
    ns = range(base, base + PERIOD)
    heights, flags = zip(*(direct(n) for n in ns))
    check(sum(flags) == 276, 'number of exceptional residues')
    for n, h in zip(ns, heights):
        check(raw_trial(n, h), ('trial rejected', n, h))
        check(not raw_trial(n, h - 1), ('shorter trial accepted', n, h))
        check(direct(n + PERIOD)[0] == h + RISE, ('translation', n, h))
    residuals = [DEN * h - STEP * n for n, h in zip(ns, heights)]
    lower = min(residuals)
    upper = max(residuals) - (DEN - 1)
    check((lower, upper) == (1976, 2021), ('envelopes', lower, upper))
    diff = [v - u for u, v in zip(heights, heights[1:] + (heights[0] + RISE,))]
    check(set(diff) == {0, 1} and sum(diff) == RISE, 'one-step increments')
    violations = {
        k: sum(direct(n + DEN*k)[0] != h + STEP*k
               for n, h in zip(ns, heights))
        for k in (1, 2, 3, 4, 6)
    }
    check(all(violations.values()), 'period minimality')
    print('Three-center comparisons:', cases)
    print('Height comparisons:', 2 * PERIOD)
    print('Corrected residue classes:', sum(flags), 'of', PERIOD)
    print('Sharp ceiling constants:', lower, upper)
    print('Failed shifts by multiples of 457:', violations)
    print('Least eventual translation:', PERIOD, RISE)


if __name__ == '__main__':
    main()
