"""Finite checks for Sharp criteria for two graph bounds in adaptive pair testing.

Run python3 check.py with Python 3.10 or later. The strict lower bounds
are mathematical arguments. This script does not search over strategies.
"""
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Use a Python interpreter without -O")


def parts(v, m):
    q, r = divmod(v, m)
    return [q] * (m - r) + [q + 1] * r


def S(v, m):
    q, r = divmod(v, m)
    return (m - r) * comb(q, 2) + r * comb(q + 1, 2)


def bounds(g, d):
    ell = g // 2 - 1
    return 2*d + S(d, g - 1), 2*d + ell + S(d - 1, g)


def strategy(g, d, t):
    """Realize the grouping prescription using ordered integer parts."""
    assert 3 <= g and 0 <= t < d
    u = parts(t, 2) + parts(d - t, g - 2)
    ell = g // 2 - 1
    assert sum(u) == d and u[-1] > 0
    w = sum(comb(x, 2) for x in u)
    end = w + u[0] * u[1]
    early = w + ell + 1 - u[-1]
    assert end == comb(t, 2) + S(d - t, g - 2)
    assert early == ell + S(t, 2) + S(d - t - 1, g - 2)
    return 2*d + max(end, early)


def first_terminal(g):
    if g < 4:
        return 1
    ell = g // 2 - 1
    t = isqrt(4 * (ell + 2) - 1) - 2
    return t * (g - 1) + 1 + int(ell == t + (t + 1)**2 // 4)


def terminal_hit(g, d):
    # Two largest balanced parts, evaluated without forming a list.
    x = (d + g - 2) // (g - 1)
    z = (d + g - 3) // (g - 1)
    return g // 2 - 1 <= x*x//4 + max(z-1, 0)


def c(t):
    return t*(t-1)//2


def signed_pair(t):
    a = t//2
    return c(a) + c(t-a)


def D(g, d, q):
    return (q+2)*d - (g-1)*c(q+1)



def early_end(g):
    ell=g//2 - 1
    q=(isqrt(4*ell+1)+1)//2
    assert (q-1)*q <= ell < q*(q+1)
    return q*g-2 + int(ell > q*(q-1)) + int(ell >= q*q)


def early_hit(g,d):
    q,r=divmod(d-1,g)
    return g//2 - 1 >= q*(q+1) + int(r>=g-2) + q*int(r==g-1)


def layer(g, d, q, s):
    assert 0 <= s <= q-2
    return D(g,d,q) + min(c(q-s), g//2 - q*(q+3)//2 + s)


def cost(g, d):
    terminal, earlier = bounds(g, d)
    if g == 2:
        assert terminal == comb(g+d, 2)-1 == max(terminal, earlier)
        return terminal
    # For q >= 2(d-1)/g, R-D'_q >= g*q/2 >= q, so later terms
    # are redundant. Include the endpoint for convenience.
    return max(terminal + int(not terminal_hit(g, d)), earlier,
               D(g,d,5) + min(2, g//2 - 17),
               *(layer(g,d,q,s) for q in range(2, 2*(d-1)//g+1) for s in range(q-1)))


def table(g):
    # Each row gives the interval, group sum, listed slopes with
    # corrections and the two neighboring threshold values.
    return {
        12: (2*g+1, 3*g-3, 4, {2:1}, 4, 6),
        18: (3*g, 4*g-4, 4, {3:1}, 7, 9),
        20: (3*g+1, 4*g-4, 5, {3:1}, 9, 9),
        22: (3*g+1, 4*g-3, 5, {3:2}, 9, 10),
        24: (3*g+1, 5*g-5, 6, {3:3, 4:1}, 9, 13),
        26: (4*g-1, 5*g-5, 6, {4:1}, 12, 13),
        28: (4*g, 5*g-5, 6, {4:1}, 13, 13),
        30: (4*g, 5*g-4, 6, {4:2}, 13, 14),
        32: (4*g, 6*g-6, 6, {4:3, 5:1}, 13, 17),
        34: (4*g+1, 6*g-6, 7, {4:3, 5:1}, 16, 17),
        36: (4*g+1, 6*g-6, 7, {4:4, 5:1}, 16, 17),
        38: (4*g+1, 6*g-5, 7, {4:5, 5:2}, 16, 18),
        40: (4*g+1, 5*g-2, 7, {4:6}, 16, None),
        42: (5*g-1, 7*g-7, 8, {5:3, 6:1}, 20, 22),
        44: (5*g, 7*g-7, 8, {5:3, 6:1}, 21, 22),
        46: (5*g, 7*g-7, 8, {5:4, 6:1}, 21, 22),
        54: (5*g+1, 8*g-8, 9, {5:7, 6:3, 7:1}, 25, 27),
    }.get(g - (g%2))


def covered(g, d):
    return g <= 39 or 42 <= g <= 47 or g in (54,55) or d <= 5*g-2


def check_parameter(g, d):
    assert covered(g, d)
    h = cost(g, d)
    if g == 2:
        return 0
    terminal, earlier = bounds(g, d)
    ell = g // 2 - 1
    z, x = parts(d, g-1)[-2:]
    a, b, k = parts(d-1, g)[:3]
    graph = ell <= x*x//4 + max(z-1, 0)
    shadow = a*b+k <= ell
    assert graph == terminal_hit(g,d) == (d >= first_terminal(g)) == (h == terminal)
    if g >= 4:
        assert shadow == early_hit(g,d) == (d <= early_end(g)) == (h == earlier)
    row = table(g)
    if not row or not row[0] <= d <= row[1]:
        assert graph or shadow, (g,d)
        assert h == max(terminal, earlier)
        return 0
    assert not graph and not shadow
    lo, hi, t, slopes, left, right = row
    if g in (40,41) and d==5*g-2:
        assert d-t == 5*(g-2)+1
        assert D(g,d,5)+1 < D(g,d,4)+6
    else:
        assert min(slopes)*(g-2) <= d-t-1 < d-t <= (max(slopes)+1)*(g-2)
    for q, offset in slopes.items():
        assert offset == max(c(t-q), ell-q*(q+3)//2 + signed_pair(t-2*q))
        if offset == 1:
            assert ell > q + (q+1)**2 // 4
        elif (q,ell) == (5,18):
            assert offset == min(2,ell-16)
        else:
            assert max(layer(g,d,q,s) for s in range(q-1)) == D(g,d,q)+offset
    assert h == max(D(g,d,q)+v for q,v in slopes.items()) == strategy(g,d,t)
    assert h == min(2*d + max(c(t)+S(d-t,g-2), ell+S(t,2)+S(d-t-1,g-2))
                    for t in range(d))
    a, b, k = parts(lo-2, g)[:3]
    assert a*b+k == left <= ell
    if right is not None:
        z, x = parts(hi+1,g-1)[-2:]
        assert x*x//4 + max(z-1,0) == right >= ell
    return h-max(terminal, earlier)


def check_ranges():
    from collections import Counter
    finite = {(g,d) for g in range(2, 238) for d in range(1, 239-g)}
    assert len(finite) == 27966
    extra = {(g,d) for g in range(2, 58) for d in range(1, 9*g+1) if covered(g,d)}
    checks = {(g,d): check_parameter(g,d) for g,d in finite | extra}
    assert min((g+d,d) for (g,d),v in checks.items() if v == 1) == (37,25)
    assert min((g+d,d) for (g,d),v in checks.items() if v == 2) == (151,121)
    assert bounds(12,25) == (67,67) and cost(12,25) == 68
    assert bounds(30,121) == (436,436) and cost(30,121) == 438
    assert cost(40,161) == strategy(40,161,7) == 582
    assert cost(38,189) == strategy(38,189,7) == 770
    assert cost(40,199) == 810 and strategy(40,199,7) == 811
    assert Counter(checks[k] for k in finite) == {0:27087,1:753,2:126}
    print("PASS. Cases with g >= 2 and n <= 238 by gap:",dict(sorted(Counter(checks[k] for k in finite).items())))
    print("PASS. Table intervals by nonzero gap:",dict(sorted(Counter(v for v in checks.values() if v).items())))


def check_general_range():
    for q in range(4,101):
        for ell in (q*(q-1),q*(q-1)+1,q*q-1,q*q,q*(q+1)-1,q*(q+1)):
            for g in (2*ell+2,2*ell+3):
                for d in (q*g-2,q*g-1,q*g,q*g+1,(q+1)*g-4):
                    if early_hit(g,d):
                        continue
                    if ell == q*(q-1):
                        t,s=2*q-2,2
                    elif ell < q*q:
                        t,s=2*q-2,1
                    else:
                        t,s=2*q-1,0
                    assert q*(g-2) <= d-t-1 < d-t <= (q+1)*(g-2)
                    assert layer(g,d,q,s) == 2*d+max(c(t)+S(d-t,g-2),ell+S(t,2)+S(d-t-1,g-2))
    print("PASS. Checked interval endpoints through q = 100.")


def check_terminal():
    # The capacities in Appendix B sum to four. The actual signed
    # counts sum to three, so equality must hold in two side bounds.
    for caps in ((1,1,1,1), (1,2,1,0), (2,1,1,0)):
        for w in range(4):
            actual = [a-int(i == w) for i,a in enumerate(caps)]
            if actual[3] < 0:
                continue
            assert sum(actual) == 3
            tight = [i for i in range(3) if caps[i] == actual[i]]
            assert len(tight) >= 2
            assert all(any(i != j for i in tight) for j in range(4))
    print("PASS. Checked all three systems of terminal capacity bounds.")


def check_appendix():
    for q in range(3,101):
        for s in range(q-2):
            j=q-s
            assert j >= 3
            assert c(j-1)+(j-1) == c(j)
            assert c(j)-1-c(j-2) == 2*j-4
            assert 4*(q-1)-s-(q+1)-2 > 1
            for a in (q+j-2,q+j-1):
                for split in range(3):
                    for t1 in range(j,q+2):
                        t2 = a+split-t1
                        if not j <= t2 <= q+1:
                            continue
                        spare = s-c(t1-q)-c(t2-q)
                        if spare < 0:
                            continue
                        if a == q+j-2:
                            assert split == 2 and spare == 0 and s <= 2
                        else:
                            assert split >= 1 and spare <= 1
                            if spare:
                                assert split == 2 and min(t1,t2,q) >= 4
    assert 2+3*4-(6+2) > 1
    print("PASS. Checked the reverse-prefix size inequalities through q = 100.")


def check_tail():
    def c(t):
        return t * (t - 1) // 2

    for q in range(2, 101):
        u, k = q*q//4, q//2
        assert u == S(q+1, 2)
        assert c(1-q) >= u and (q == 2 or c(1-q) > u)
        assert q*(q+3)//2 - (q + (q+1)**2//4) == u
        charges = [S(t, 2) - q*t + 2*c(q+1) for t in range(q+4)]
        assert all(x >= y for x, y in zip(charges, charges[1:]))
        assert charges[q] > u
        assert charges[-3:] == [u, u-k, u-q+1]
        # Odd-cycle estimate and the loss from an unbalanced partition.
        n = q+2
        assert n*n//4 - ((n-1)**2//4 + 1) == k
        for j in range(2, (n-1)//2 + 1):
            outside = n - 2*j - 1
            assert outside**2//4 + j*outside + 2*j+1 <= (n-1)**2//4 + 1
        for a in range(n+1):
            delta = c(a) + c(n-a) - S(n, 2)
            assert min(a, n-a) >= k + 1 - delta
        for a in range(1, q+3):
            charge = c(a-q) + a - 1
            assert charge >= q-1
            assert (charge == q-1) == (a in (q-1, q))
            for rho in (0, 1):
                d0 = max(c(a-q), 2*rho)
                b0 = k - 1 + rho - d0
                assert d0 >= q-a + rho
                assert a >= b0+k+1

    for g in range(3, 100001):
        first = first_terminal(g)
        assert terminal_hit(g, first)
        assert first == 1 or not terminal_hit(g, first-1)
        if g >= 4:
            last = early_end(g)
            assert early_hit(g,last) and not early_hit(g,last+1)
    assert first_terminal(48) == 331 and early_end(48) == 239
    print("PASS. Checked Appendix B inequalities through q = 100 and thresholds through g = 100,000.")


def check_infinite_family():
    for q in range(2, 101):
        for g in (q*(q+3)+2,q*(q+3)+3):
            for d in (q*g+1,(q+1)*(g-1)):
                terminal, earlier = bounds(g,d)
                assert terminal == earlier == D(g,d,q)
                for j in range(2,q+1):
                    assert layer(g,d,q,q-j) == terminal + min(c(j),q-j+1)
    print("PASS. Checked the unbounded-gap family through q = 100.")


if __name__ == "__main__":
    check_ranges()
    check_general_range()
    check_terminal()
    check_appendix()
    check_tail()
    check_infinite_family()
