"""Check the one- and multi-component inequalities by exact arithmetic."""
from fractions import Fraction
from functools import cache

assert __debug__
if not __debug__:
    raise RuntimeError("Please leave Python assertions enabled")
bc = int.bit_count
SPOOL = (3, 12, 21, 48)
OPOOL = (6, 11, 12)
TPOOL = (3, 5, 6)


def size(e):
    return max(e).bit_length()


def conv(a, b):
    x = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                x[i + j] += u * v
    return tuple(x)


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
    triangle = counts(TPOOL)
    assert triangle == (0, 0, 3, 1)
    assert tuple(2 * r * a // 3 for r, a in enumerate(triangle))[:-1] + (1,) == (0, 0, 4, 1)
    assert polyadd(conv(a, a), conv(g, g), -1) == (5, 14, 14, 6, 1)
    assert all(t >= u for t, u in zip((4, 6, 2), (4, 4, 0)))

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


checkfirst()
print("Polynomial inequalities verified.")
