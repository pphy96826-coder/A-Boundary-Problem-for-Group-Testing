"""Integer arithmetic for the capacity recurrence and the ten-row proof.

Each tuple B represents a product of ordinary independent symbols.
-43 stands for the restricted factor F of the paper. No data file is used.
"""
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import prod


def require(ok):
    if not ok:
        raise ArithmeticError("table check failed")


@cache
def C(r, h):
    if r < 0 or h < 0:
        return 0
    if r == 0:
        return 1 << h
    return max((2*C(r-1, h-2) + C(r-1, h-1)) // 3,
               C(r-2, h-1) // 5)


def b(m):
    return (23*m+13)//14


def c(s, j):
    return max(C(s, j), C(s+5, j+8))


# The last entry has no auxiliary factor.
rows = [
    ((4,5,5), 4, 13), ((4,5), 6, 14), ((4,), 8, 15),
    ((-43,), 6, 15), ((5,5,5,5), 3, 14), ((4,4,4), 5, 14),
    ((5,5,5), 5, 15), ((5,5), 7, 16), ((5,), 9, 17), ((), 11, 18)
]


def retentions(B):
    if B == (-43,):
        points = [(x,y,z) for x,y,z in product(range(5),range(5),range(3))
                  if x == 0 or y == 0 or z == 0]
        result = {sum((i >> x & 1)*(j >> y & 1)*(k >> z & 1)
                      for x,y,z in points)
                  for i,j,k in product(range(32),range(32),range(8))}
        require(len(points) == 43 and not result & {31,32})
        return [(a,) for a in sorted(result - {0})]
    batches = [combinations_with_replacement(range(1,v+1), len(list(g)))
               for v,g in groupby(B)]
    return [sum(blocks, ()) for blocks in product(*batches)]


def index(B, s, j, current):
    row = (tuple(sorted(B)), s, j)
    require(row in rows[:current-1])
    return rows.index(row)+1


def check_row(current, B, s, j):
    n = prod(map(abs, B))
    U, V, D = c(s, j-1), c(s-2, j-1), c(s, j-2)
    lo, hi = (3*n-c(s-1, j-1)+1)//2, c(s-1, j-2)
    require(n > hi)
    refs = [[], [], []]
    for v in retentions(B):
        a = prod(v)
        for k, allowed in enumerate([n-U <= a <= U, lo <= a <= hi]):
            if not allowed:
                continue
            require(B != (-43,))
            if k == 1 and B == (5,5) and v == (4,4):
                ref = index((-43,), s-1, j-1, current)
            else:
                # Take membership and remove all binary factors.
                remaining = tuple(x for x in v if x > 3)
                r = s-k+v.count(3)
                h = j-1-k-v.count(2)
                if r == s and h == j-2 and prod(remaining) > D:
                    ref = "*"
                else:
                    ref = index(remaining, r, h, current)
            refs[k].append(str(ref))
    if 5*n <= V:
        refs[2].append(str(index(B+(5,), s-2, j-1, current)))
    interval = "-" if lo > hi else (str(lo) if lo == hi else f"{lo}-{hi}")
    groups = [",".join(sorted(group)) if group else "-" for group in refs]
    print(current, B, s, j, U, interval, V, D, *groups)


def verify():
    for s in range(14):
        require((5*s+2)//3 == b(s))
    for i, row in enumerate(rows, 1):
        check_row(i, *row)
    exceptions = set()
    for m in range(19):
        for k in range(m//2+1):
            r, h = m-2*k, b(m)-k-1
            if 5**k > C(r, h):
                continue
            exceptions.add((m,k))
            require(any(((5,)*k, r-d, h-e) in rows
                        for d,e in [(0,0),(5,8)]))
    require(exceptions == {(m,k) for m in (11,16) for k in range(4)} | {(16,4)})
    print("Verified the lower bounds for all 100 pairs with 0 <= 2k <= m <= 18.")


if __name__ == "__main__":
    verify()
