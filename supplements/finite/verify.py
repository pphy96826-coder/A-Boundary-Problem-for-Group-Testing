"""Finite zero-error OR-test lower bounds, Python 3.10 or newer.
All comparisons use integers. Input .cert files are untrusted hints.
The 37-item first stage uses exact-layer counts. All other stages may
use same-parity weighted counts.
"""

from ast import literal_eval
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product
from operator import mul
from math import comb
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")
# Map each supported n to d, excluded height, emitted states, distinct
# states, and the exact number of expanded nodes.
ROOTS = {
    37: (12, 34, 682, 677, 1376),
    40: (13, 37, 775, 764, 5291),
    43: (14, 40, 2473, 2441, 20787),
}
MAX_D = max(row[0] for row in ROOTS.values())
bc = int.bit_count


@lru_cache(maxsize=40000)
def conv(a, b):
    x = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                x[i + j] += u * v
    return tuple(x)


@cache
def binom(f):
    return tuple(comb(f, i) for i in range(f + 1))


@cache
def coeff(k, s):
    if k:
        return conv((0, 3, 3, 1), coeff(k - 1, s))
    if s:
        return conv((0, 0, 0, 7, 12, 6, 1), coeff(k, s - 1))
    return (1,)


@cache
def pairs(i):
    if i:
        return conv((0, 2, 1), pairs(i - 1))
    return (1,)


def minpoly(x, y):
    return tuple(min(i, j) for i, j in zip(x, y))


@cache
def W(k, e=54):
    if k == 0:
        return (1,)
    z = W(k - 1, e)
    A = conv((0, 3 * (1000 + e), 3 * (1000 + e), 1000 + e), z)
    B = conv((0, 3000 - e, 4000, 1000 + e), z)
    return minpoly(A, B)[:-1] + (1000**k,)


@cache
def VS(s, e=333):
    if s == 0:
        return (1,)
    z = VS(s - 1, e)
    A = conv((0, 0, 0) + tuple(i * (1000 + e) for i in (7, 12, 6, 1)), z)
    B = conv((0, 0, 0, 7000 - e, 16000, 9000 + e, 1000 + e), z)
    R = conv((0, 0, 0, 8000, 16000, 8000, 1333), z)
    return minpoly(minpoly(A, B), R)[:-1] + (1000**s,)


def polyadd(a, b, sg=1):
    L = max(len(a), len(b))
    x = list(a) + [0] * (L - len(a))
    for i, q0 in enumerate(b):
        x[i] += sg * q0
    return tuple(x)


def checkfirst():
    # Use coefficients divided by the lowest power of X. K, S, O in order.
    a = (3, 3, 1)
    r = (7, 12, 6, 1)
    o = (4, 4, 1)
    g = (2, 1)
    h = (4, 4, 1)
    j = (3, 1)
    u = (8000, 16000, 8000, 1333)
    v = (6667, 16000, 9333, 1333)
    z = (4000, 4666, 1000)

    # Confirm local counts by direct enumeration, independently of pol().
    # SPOOL has inner bits 0,2,4 and outer bits 1,3,5.
    # OPOOL has a,b,c,h at bits 0,1,3,2 respectively.
    def counts(e, good=0):
        out = [0] * (size(e) + 1)
        for mask in range(1 << size(e)):
            if not (mask & good) and all(mask & row for row in e):
                out[bc(mask)] += 1
        return tuple(out)

    assert counts((7,)) == (0,) + a
    assert counts((7,), 1) == (0,) + g + (0,)
    assert counts(SPOOL) == (0, 0, 0) + r
    assert counts(SPOOL, 2) == (0, 0, 0) + h + (0,)
    assert counts(SPOOL, 2 | 8) == (0, 0, 0, 2, 1, 0, 0)
    assert counts(OPOOL) == (0, 0) + o
    assert counts(OPOOL, 1) == (0, 0) + j + (0,)
    assert stronger(TPOOL) == (0, 0, 4, 1)

    def check(left, right, d):
        assert len(left) == len(right) and all(d * x >= y for x, y in zip(left, right)), (
            left,
            right,
            d,
        )

    def two(x, y, b, c, w, t):
        check(polyadd(conv(x, y), conv(b, c), -1), conv(w, t), 2 * 1000**2)

    check((8, 24, 24, 8), u, 1000)
    check((10, 22, 12, 2), u, 1000)
    check((6, 6, 2), z, 1000)
    check((4, 8, 4), z, 1000)
    two(r, r, h, h, u, u)
    two(r, o, h, j, v, z)
    check(
        polyadd(conv(conv(o, o), o), conv(conv(j, j), j), -1), conv(conv(z, z), z), 2 * 1000**3
    )
    for e in [54, 75, 95]:
        q = (3000 - e, 4000, 1000 + e)
        check((4, 6, 2), q, 1000)
        two(a, a, g, g, q, q)
        two(a, r, g, h, q, u)
        two(a, o, g, j, q, z)

    def mixed(A, G, L, U, c):
        D = c.denominator
        N = c.numerator
        unit = U[-1]
        check(A, tuple(D * u0 for u0 in U), N * unit)
        B = polyadd(A, G, -1)
        Y = polyadd(tuple(N * t for t in B), tuple((2 * D - N) * t for t in L))
        check(Y, tuple(D * u0 for u0 in U), unit)

    mixed(o, j, (4, 1), z, Fraction(4, 3))
    mixed(conv(o, o), conv(j, j), conv((4, 1), (4, 1)), conv(z, z), Fraction(4, 3))


def size(e):
    return max(e).bit_length()


@lru_cache(maxsize=13000)
def pol(e):
    n = size(e)
    terms = {0: 1}
    for r in e:
        z = terms.copy()
        for j, c in terms.items():
            z[r | j] = z.get(r | j, 0) - c
        terms = z
    p = [0] * (n + 1)
    for j, c in terms.items():
        p[n - bc(j)] += c
    return tuple(sum(a * comb(q, k) for q, a in enumerate(p) if a) for k in range(n + 1))


@lru_cache(maxsize=22000)
def poly(E):
    return pol(E[0]) if len(E) == 1 else ((1,) if not E else conv(pol(E[0]), poly(E[1:])))


@lru_cache(maxsize=60000)
def raw(n, d, k, E):
    f = n - 3 * k - sum(size(e) for e in E)
    if d < 0 or d > n or f < 0 or k < 0:
        return 0
    return coefficient(conv(coeff(k, 0), poly(E)), binom(f), d)


# All occurrences of coefficient now count d,d-2,... simultaneously.
# Only the extraction changes. Generating polynomials themselves stay unchanged.
@lru_cache(maxsize=30000)
def even_prefix(poly):
    x = list(poly[: MAX_D + 1])
    x.extend([0] * (MAX_D + 1 - len(x)))
    for i in range(2, MAX_D + 1):
        x[i] += x[i - 2]
    return tuple(x)


def coefficient(a, b, index):
    if index < 0:
        return 0
    assert index <= MAX_D
    return sum(map(mul, a, even_prefix(b)[index::-1]))


SPOOL = (3, 12, 21, 48)
OPOOL = (6, 11, 12)
TPOOL = (3, 5, 6)


def stronger(e):
    if len(e) % 2 and len(e) >= 3 and size(e) == len(e):
        if all(w.bit_count() == 2 for w in e) and all(
            sum((w >> i) & 1 for w in e) == 2 for i in range(size(e))
        ):
            # Each e is connected after normalization. Check every tested position.
            u = pol(e)
            w = tuple(2 * x * i // size(e) for i, x in enumerate(u))[:-1] + (1,)
            if all(all(y >= x for x, y in zip(w, r)) for r in forced(e)):
                return w
    if (
        e == OPOOL
        or len(e) == 3
        and size(e) == 4
        and tuple(sorted(t.bit_count() for t in e)) == (2, 2, 3)
        and pol(e) == (0, 0, 4, 4, 1)
    ):
        # Check O configuration by exact isomorphism
        r = [t for t in e if t.bit_count() == 2]
        v = next(t for t in e if t.bit_count() == 3)
        if (r[0] & r[1]).bit_count() == 1 and not v & (r[0] & r[1]):
            return (0, 0, 4000, 4666, 1000)
    return pol(e)


@cache
def forced(e):
    n = size(e)
    r = [[0] * (n + 1) for i in range(n)]
    for x in range(1 << n):
        if all(x & v for v in e):
            for i in range(n):
                if (x >> i) & 1:
                    r[i][x.bit_count()] += 2
    return tuple(map(tuple, r))


stronger = cache(stronger)


@lru_cache(maxsize=22000)
def extraw(E):
    if not E:
        return (1,)
    return conv(stronger(E[0]), extraw(E[1:]))


def mixed(k, j):
    for a in (75, 54, 95, 0) if k else (0,):
        for s in (333, 0) if j else (0,):
            u = W(k, a) if a else coeff(k, 0)
            v = VS(j, s) if s else coeff(0, j)
            yield conv(u, v)


def enough(n, d, k, E, t):
    if t < 0:
        return True
    f = n - 3 * k - sum(size(e) for e in E)
    if f < 0 or d < 0 or d > n:
        return False
    j = E.count(SPOOL)
    p = conv(extraw(tuple(e for e in E if e != SPOOL)), binom(f))
    return any(coefficient(w, p, d) > w[-1] * p[-1] << t for w in mixed(k, j))


# Normalize a set of arbitrary retained marks, possibly disconnected.
@lru_cache(maxsize=48000)
def normalize(e):
    e = frozenset(x for x in e if not any(x != y and (x & y) == y for y in e))
    if 0 in e:
        return None
    s = sum(x.bit_count() == 1 for x in e)
    r = set(x for x in e if x.bit_count() > 1)
    p = k = 0
    E = []
    while r:
        x = r.pop()
        y = {x}
        while True:
            z = {a for a in r if a & x}
            if not z:
                break
            r -= z
            y.update(z)
            for v in z:
                x |= v
        mask = [i for i in range(x.bit_length()) if x >> i & 1]
        if len(y) == 1 and len(mask) == 2:
            p += 1
        elif len(y) == 1 and len(mask) == 3:
            k += 1
        else:
            T = tuple(
                sorted(sum(1 << j for j, b in enumerate(mask) if (v >> b) & 1) for v in y)
            )
            E.append(isom(T))
    return (s, p, k, tuple(sorted(E)))


@lru_cache(maxsize=25000)
def isom(e):
    # A simple valid relabeling heuristic using degrees then repeated refinement.
    x = size(e)
    bv = tuple(1 << j for j in range(x))
    color = (0,) * x
    for j in range(x):
        hv = {r: tuple(sorted(color[l] for l, b in enumerate(bv) if b & r)) for r in e}
        s = tuple(
            (color[i], tuple(sorted(hv[r] for r in e if r & b))) for i, b in enumerate(bv)
        )
        dic = {k: i for i, k in enumerate(sorted(set(s)))}
        new = tuple(dic[k] for k in s)
        if color == new:
            break
        color = new
    o = sorted(bv, key=lambda b: color[b.bit_length() - 1])
    u = tuple(sorted(sum(1 << i for i, b in enumerate(o) if b & r) for r in e))
    if len(e) == 4 and x == 6 and tuple(sorted(t.bit_count() for t in e)) == (2, 2, 2, 3):
        r = [t for t in e if t.bit_count() == 2]
        v = next(t for t in e if t.bit_count() == 3)
        if sum(r) == (1 << 6) - 1 and all((a & v).bit_count() == 1 for a in r):
            assert all(not x & y for i, x in enumerate(r) for y in r[:i])
            return SPOOL
    return u


@lru_cache(maxsize=10000)
def initials(e):
    C = {}
    for i in range(size(e)):
        u = 1 << i
        r = tuple(x for x in e if x & u)
        C[r] = C.get(r, 0) | u
    return tuple(C.values())


@lru_cache(maxsize=35000)
def part(e, q):
    k = normalize(tuple(x & ~q for x in e))
    if k is None:
        return None
    s, i, h, F = k
    f = size(e) - q.bit_count() - s - 2 * i - 3 * h - sum(size(a) for a in F)
    p = conv(conv(coeff(h, 0), poly(F)), conv(pairs(i), binom(f)))
    return k, (0,) * s + p


@lru_cache(maxsize=36000)
def qparts(e, outer, d, threshold):
    out = {}
    qcells = initials(e)

    def visit(q, j):
        r = part(e, q)
        if r is None:
            return
        st, w = r
        if coefficient(w, outer, d) < threshold:
            return
        out.setdefault((q.bit_count(), st, w), []).append(q)
        for i in range(j, len(qcells)):
            m = qcells[i] & ~q
            if m:
                visit(q | (m & -m), i)

    visit(0, 0)
    return tuple((a, b, c, tuple(D)) for (a, b, c), D in out.items())


@lru_cache(maxsize=15000)
def pinbad(e, b):
    # Delete the constraints met by this particular defective.
    assert b.bit_count() == 1 and any(b & r for r in e)
    return normalize(tuple(x for x in e if not x & b))


@lru_cache(maxsize=65000)
def bound(n, d, k, E, t):
    if d < 0 or d > n:
        return False
    if t < 0:
        return raw(n, d, k, E) > 0
    if t == 0:
        return raw(n, d, k, E) > 1
    return enough(n, d, k, E, t)


def pin_child(e0, bit, n, d, k, E, t):
    """Positive restriction. The argument t is the full parent budget."""
    assert n > d > 0
    rest = list(E)
    rest.remove(e0)
    singles, pairs_left, triples, parts = pinbad(e0, bit)
    # The pinned item is absent from the normalization input. Charge it
    # separately, even if deleting its incident pools removed every mark.
    removed = 1 + singles + pairs_left
    return (
        n - removed,
        d - removed,
        k + triples,
        tuple(sorted(tuple(rest) + parts)),
        t - 1 - pairs_left,
    )


@lru_cache(maxsize=28000)
def positive(E, X, a, b, y):
    # add one complete query as new constraint
    V = list(E)
    A = []
    shift = 0
    m = 0
    for e, t in X:
        V.remove(e)
        A.extend(w << shift for w in e)
        m |= t << shift
        shift += size(e)
    for k in range(a + b):
        A.append(7 << shift)
        m |= (1 if k < a else 3) << shift
        shift += 3
    if shift + y > 15:
        return None
    A.append(m | (((1 << y) - 1) << shift))
    s, i, h, H = normalize(tuple(A))
    return (s, i, h, tuple(sorted(tuple(V) + H)))


@lru_cache(maxsize=21000)
def polyW(E, k, j):
    P = extraw(E)
    return tuple(conv(P, w) for w in mixed(k, j))


@lru_cache(maxsize=60000)
def witness(V, p, u, bad, t):
    j = V.count(SPOOL)
    x = tuple(v for v in V if v != SPOOL)
    return any(coefficient(w, p, bad) > w[-1] << t for w in polyW(x, u, j))


def ways(n, d, k, E, t):
    tot = raw(n, d, k, E)
    f = n - 3 * k - sum(size(e) for e in E)
    half = 1 << (t - 1)
    assert f >= 0
    # Restrict a positive branch to selected positions of K components.
    # All other components can retain their weights.
    if k:
        stopB = witness(E, conv((0, 2, 3, 1), binom(f)), k - 1, d, t - 1)
        upper = k + 1
        for j0 in range(2, min(k, 6) + 1):
            if witness(
                E, conv(polyadd(coeff(j0, 0), pairs(j0), -1), binom(f)), k - j0, d, t - 1
            ):
                upper = j0
                break
    else:
        stopB = False
        upper = 1
    # First enumerate all ways to intersect the smaller non-isolated components.
    outer = conv(coeff(k, 0), binom(f))
    for part in product(
        *(
            qparts(e, conv(outer, poly(E[:i] + E[i + 1 :])), d, tot - half)
            for i, e in enumerate(E)
        )
    ):
        z = sum(w[0] for w in part)
        s, i, h = (sum(w[1][j] for w in part) for j in range(3))
        r = tuple(sorted(u for w in part for u in w[1][3]))
        V = tuple(e for e, w in zip(E, part) if not w[0])
        H = tuple((e, w) for e, w in zip(E, part) if w[0])
        P = poly(tuple(e for e, w in H))
        Pv = (1,)
        for e, w in H:
            Pv = conv(Pv, w[2])
        base = conv(poly(V), Pv)
        # a triples contribute one tested item, b triples contribute two.
        # y counts tested free items, z counts tested items in E.
        for b in range(min(upper, 1 if stopB else k + 1)):
            for a in range(upper - b):
                v0 = conv(base, conv(coeff(k - a - b, 0), pairs(a)))
                if tot - coefficient(v0, binom(f), d - b) > half:
                    break
                for y in range(f + 1):
                    if a + b + y + z == 0:
                        continue
                    v = coefficient(v0, binom(f - y), d - b)
                    if tot - v > half:
                        break
                    if v > half or v <= 0 or v >= tot:
                        continue
                    # untouched components have their full weight at positive child
                    out = conv(conv(coeff(a + b, 0), P), binom(f))
                    neg = (0,) * b + conv(conv(Pv, pairs(a)), binom(f - y))
                    pos = polyadd(out, neg, -1)
                    if witness(V, pos, k - a - b, d, t - 1):
                        continue
                    nn = n - 2 * a - 3 * b - y - z - s - i
                    dd = d - a - b - s - i

                    # Every accepted case is a restriction of one branch with a smaller budget.
                    # Negative answer. Pair compression needs a remaining good item.
                    if nn > dd and impossible(nn, dd, k - a - b + h, r, t - 1 - a - i):
                        continue
                    if y >= 3 and impossible(n, d, k + 1, E, t - 1):
                        continue
                    if y >= 4 and impossible(n, d, k, tuple(sorted(E + ((15,),))), t - 1):
                        continue
                    if (
                        a
                        and y
                        and impossible(n, d, k - 1, tuple(sorted(E + (isom((7, 9)),))), t - 1)
                    ):
                        continue
                    if (a + b or y) and impossible(n - 1, d - 1, k - int(y == 0), E, t - 1):
                        continue

                    def pin_every_representative(e, w):
                        return all(
                            any(
                                impossible(*pin_child(e, 1 << j, n, d, k, E, t))
                                for j in range(size(e))
                                if q >> j & 1
                            )
                            for q in w[3]
                        )

                    if any(pin_every_representative(e, w) for e, w in H):
                        continue
                    # If a size limit is exceeded this optional route is omitted.
                    if y + z + a + 2 * b <= (5 if z else 6):
                        for U in product(*(w[3] for e, w in H)):
                            r0 = positive(E, tuple((e, u) for (e, w), u in zip(H, U)), a, b, y)
                            if r0 is None:
                                break
                            s1, i1, k1, V1 = r0
                            if not impossible(
                                n - s1 - i1, d - s1 - i1, k - a - b + k1, V1, t - 1 - i1
                            ):
                                break
                        else:
                            continue
                    # Three further positive restrictions use any two sampled positions
                    # within one triple, one position apiece from two triples, or one
                    # position from a triple and two previously free positions.
                    if b and impossible(n - 1, d - 1, k - 1, E, t - 2):
                        continue
                    if a >= 2 and impossible(
                        n, d, k - 2, tuple(sorted(E + (isom((7, 56, 9)),))), t - 1
                    ):
                        continue
                    if (
                        a
                        and y >= 2
                        and impossible(n, d, k - 1, tuple(sorted(E + (isom((7, 25)),))), t - 1)
                    ):
                        continue
                    if y >= 5 and impossible(n, d, k, tuple(sorted(E + ((31,),))), t - 1):
                        continue
                    yield z, s, i, r, a, b, y


DPOOL = (17, 34, 68, 136, 304, 704, 768)


def d_alias(e):
    if len(e) == 7 and size(e) == 10:
        P = [x for x in e if x.bit_count() == 2]
        R = [x for x in e if x.bit_count() == 3]
        if len(P) == 5 and len(R) == 2 and not R[0] & R[1] and sum(P) == 1023:
            if all((x & y).bit_count() <= 1 for x in P for y in R) and all(
                x & (R[0] | R[1]) for x in P
            ):
                assert all(not x & y for i, x in enumerate(P) for y in P[:i])
                return DPOOL
    return e


def alias(pt):
    n, d, k, E, t = pt
    return n, d, k, tuple(sorted(map(d_alias, E))), t


allowed = set()
checked = set()
stack = []


def impossible(n, d, k, E, t):
    # Only use the synchronization lemma with a good item remaining.
    assert n > d
    pt = n, d, k, E, t
    if stack:
        assert t < stack[-1]
    if pt in checked or bound(*pt):
        return True
    if pt not in allowed:
        return False
    assert t > 0 and raw(n, d, k, E) > 1
    stack.append(t)
    try:
        missed = next(ways(*pt), None)
        assert missed is None, (pt, missed)
    finally:
        stack.pop()
    checked.add(pt)
    return True


def verify(exe, n, d, t, expected, distinct, expanded):
    location = Path(__file__).resolve().parent
    allowed.clear()
    checked.clear()
    with (location / f"proof{n}.cert").open(encoding="ascii") as stream:
        for line in stream:
            pt = literal_eval(line)
            assert pt not in allowed, "Repeated hint"
            allowed.add(pt)
    assert len(allowed) == expanded, "Wrong number of hints"
    args = [exe, str(n), str(d), str(t)]
    if n != 37:
        args.append(str(location / f"early{n}.cert"))
    run = subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True)
    pts = set()
    lines = run.stdout.splitlines()
    assert len(lines) == expected, (n, len(lines), expected)
    for line in lines:
        nn, dd, tt, *rows = map(int, line.split())
        assert 0 <= dd < nn <= n and all(0 < r < 1 << nn for r in rows)
        s, i, k, E = normalize(tuple(sorted(rows)))
        assert s == i == 0
        pts.add(alias((nn, dd, k, E, tt)))
    assert len(pts) == distinct, (n, len(pts), distinct)
    for pt in sorted(pts):
        assert impossible(*pt), pt
    assert checked == allowed, "Unused certificate entries"
    print(
        "M(%d,%d) > %d. Verified %d terminal states and %d nontrivial nodes."
        % (n, d, t, len(pts), len(checked)),
        flush=True,
    )
    # Rows are independent. Limit memory by releasing the larger caches.
    for fn in (
        conv,
        pol,
        poly,
        raw,
        stronger,
        forced,
        extraw,
        normalize,
        isom,
        initials,
        part,
        qparts,
        pinbad,
        bound,
        positive,
        polyW,
        witness,
        even_prefix,
    ):
        fn.cache_clear()


if __name__ == "__main__":
    checkfirst()
    if len(sys.argv) < 2:
        raise SystemExit("Use bash run.sh [n ...]")
    selected = list(map(int, sys.argv[2:])) or list(ROOTS)
    for n in selected:
        if n not in ROOTS:
            raise SystemExit(f"Unsupported root {n}")
        verify(sys.argv[1], n, *ROOTS[n])
