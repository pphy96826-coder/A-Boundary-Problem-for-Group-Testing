"""Arithmetic and physical tests for the five-way group problem."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def require(ok):
    if not ok:
        raise ArithmeticError("verification failed")


# Each of the symbols 0,1,2,3 can be tested by a single item.
# No question asks for symbol 4.
def packet():
    words = list(product(range(5), repeat=3))
    seen = set()

    def visit(group, h, test):
        yes, no = [], []
        require(h > 0 and 1 <= len(test) <= 3)
        require(all(0 <= i < 3 and 0 <= a < 4 for i, a in test))
        for p in group:
            (yes if any(p[i] == a for i, a in test) else no).append(p)
        require(yes and no)
        return yes, no

    def finish(group, h):
        # For independent remaining factors of size at most four, split
        # one factor into equal or nearly equal parts and repeat.
        if len(group) == 1:
            require(h >= 0 and group[0] not in seen)
            seen.add(group[0])
            return
        for i in range(3):
            values = sorted({p[i] for p in group})
            if len(values) > 1:
                require(len(values) <= 4)
                a = values[:len(values)//2]
                for child in visit(group, h, [(i,b) for b in a]):
                    finish(child, h-1)
                return
        raise ArithmeticError("indistinguishable")

    def seven(group, i, a, j):
        # The first factor has three values including a.
        # The second has five. Either the first equals a or the second equals 0.
        require(len(group) == 7)
        yes, no = visit(group, 3, [(j,1), (j,2), (j,3)])
        finish(yes, 2)
        for child in visit(no, 2, [(i,a)]):
            finish(child, 1)

    pos, neg = visit(words, 7, [(0,0), (1,0), (2,0)])
    finish(neg, 6)
    pos, neg = visit(pos, 6, [(0,1), (1,0)])
    for child in visit(neg, 5, [(2,0)]):
        finish(child, 4)
    pos, neg = visit(pos, 5, [(0,0), (0,1)])
    seven_rows, eight = visit(neg, 4, [(0,2), (2,0)])
    finish(eight, 3)
    seven(seven_rows, 0, 2, 2)
    pos, neg = visit(pos, 4, [(0,0), (2,1), (2,2)])
    for child in visit(pos, 3, [(2,1), (2,2)]):
        finish(child, 2)
    seven(neg, 2, 0, 1)
    require(len(seen) == 125)
    print("All 125 assignments identified in at most seven tests of size at most three.")


# n, t, d, strict ratio bound, maximum f, earlier successor rows.
rows = [
    (1, 0, 4, F(65,64), 5, []),
    (1, 0, 1, F(26,25), 2, [1]),
    (1, 4, 5, F(325,324), 2, []),
    (6, 3, 5, F(325,324), 2, [3]),
    (7, 2, 7, F(8125,8064), 5, []),
    (7, 2, 4, F(65,63), 2, [4,5]),
    (8, 0, 4, F(65,64), 4, [1]),
    (8, 0, 1, F(26,25), 1, [2,7]),
    (8, 4, 5, F(325,324), 1, [3,4]),
    (9, 2, 5, F(325,324), 3, [4,9]),
    (9, 2, 2, F(416,405), 0, [6,10]),
    (10, 0, 5, F(65,64), 5, [1,10]),
    (10, 0, 2, F(26,25), 2, [2,7,11,12]),
    (11, 1, 1, F(832,825), 0, []),
    (13, 0, 0, F(128,125), 0, [8,13,14]),
]


def options(t, f):
    # Up to three ordinary factors may be touched.
    for x in range(min(3,t)+1):
        for y in range(min(3-x,f)+1):
            for z in range(4-x-y):
                for b in combinations_with_replacement((2,3), y):
                    for c in combinations_with_replacement((3,4), z):
                        sizes = (2,)*x + b + c
                        yield x, y, z, sizes


def table():
    lookup = {(n,t,d,R): i for i,(n,t,d,R,_,_) in enumerate(rows,1)}
    states, cases = 0, 0
    for i, (n,t,d,R,top,targets) in enumerate(rows,1):
        require(d <= 7 and 1 < R < F(11,10))
        reaches = set()
        for f in range(top+1):
            states += 1
            for x,y,z,sizes in options(t,f):
                for a in range(1,n+1):
                    u = F(a*prod(sizes), n*3**x*4**y*5**z)
                    if 2*max(u,1-u) >= R:
                        continue
                    cases += 1
                    n1 = a if a > 5 else 1
                    t1 = t-x+sizes.count(3)+(a==3)
                    f1 = f-y+sizes.count(4)+(a==4)
                    d1 = d+z-(a==5)
                    j = lookup[n1,t1,d1,R/(2*u)]
                    require(f1 <= rows[j-1][4] and (j < i or (j == i and f1 < f)))
                    if j < i:
                        reaches.add(j)
        require(sorted(reaches) == targets)
    require((states,cases) == (49,122))
    print("All 49 states and 122 possible retention patterns verified.")


def boundaries():
    for ratio, ends in [(F(1), (87,28,56)), (F(26,25), (90,34,62)),
                        (F(3328,3125), (93,37,65))]:
        for j,end in enumerate(ends):
            require(end % 3 == j)
            for r in range(j,end+4,3):
                h = (7*r+2)//3
                require(r == 0 or ((1 << (h-1)) < ratio*5**r) == (r <= end))
    require(F(26,25)*F(125,128)**2 < 1)
    require(F(3328,3125)*F(25,26) == F(128,125))
    require(F(3328,3125)*F(125,128) == F(26,25))
    print("All residue-class endpoints verified.")


if __name__ == "__main__":
    packet()
    table()
    boundaries()
