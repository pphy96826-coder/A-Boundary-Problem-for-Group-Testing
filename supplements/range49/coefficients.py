"""Check the direct triple rows with unbounded integers."""
from math import comb
from pathlib import Path
from re import findall

D = 15
UNIT = 1 << 30
SEED = tuple(UNIT if i % 2 == 0 else 0 for i in range(D + 1))
A = 0, 3, 3, 1
C = 0, 0, 5, 14, 14, 6, 1


def require(ok):
    if not ok:
        raise ValueError("coefficient check failed")


def mul(a, b):
    z = [0] * (D + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[:D + 1 - i]):
            z[i + j] += x*y
    return tuple(z)


def rows(schedule):
    require(len(schedule) == D)
    rs = [SEED]
    ordinary = SEED
    for k, e in enumerate(schedule, 1):
        require(0 <= e <= 40)
        p = rs[-1]
        ordinary = mul(A, ordinary)
        X = mul(tuple((40+e)*c for c in A), p)
        Y = mul((0, 120-e, 160, 40+e), p)
        single = mul((0, 160, 160), p)
        if k >= 2:
            double = mul(tuple(80*c for c in C), rs[-2])
        r = []
        for i in range(D + 1):
            cap = Y[i] + (X[i-1]-40*r[i-1] if i else 0)
            v = min(X[i], cap, single[i])
            if k >= 2:
                v = min(v, double[i])
            r.append(v // 40)
        valid = mul((1, 1), r)
        for i, v in enumerate(r):
            require(0 <= 40*v <= X[i] and 40*v <= single[i])
            require(40*valid[i] <= Y[i] + (X[i-1] if i else 0))
            require(k == 1 or 40*v <= double[i])
            require(v <= (1 << k)*ordinary[i])
            require(ordinary[i] > 2*UNIT or v <= ordinary[i])
        rs.append(tuple(r))
    return rs


def schedules():
    data = Path(__file__).with_name('prices.hpp').read_text()
    return [tuple(map(int, row.split(','))) for row in findall(r'\{([0-9, ]+)\}', data)]


if __name__ == '__main__':
    tables = [rows(s) for s in schedules()]
    require(len(tables) == 54)
    print(f"Checked {len(tables)*D} rows and {len(tables)*D*(D+1)} coefficients.")
    free = tuple(comb(10, i) for i in range(11))
    exact = free
    for _ in range(12):
        exact = mul(exact, A)
    same_parity = sum(exact[15::-2])
    weighted = mul(free, tables[15][12])[15]
    require(exact[15] == 863060184 and same_parity == 874751886)
    require(weighted == 1200081212336743500)
    require(same_parity <= 2**30 < weighted // UNIT)
    print("T(46,15,12) > 30. Exact count", exact[15],
          "parity count", same_parity, "rounded lower weight", weighted // UNIT)
