"""Python 3.10+. True 证明高度 h 不够，False 只表示本程序未排除。"""
from functools import cache
from math import comb


def reject(n, d, h, pools=()):
    if h < 0 or h >= n - 1 or not 0 < d < n:
        return False
    # 去重并只保留包含极小的阳性池。孤立单项直接删除，孤立对压缩。
    p = sorted(x for x in set(pools) if all(x == y or x & y != y for y in pools))
    if 0 in p:
        return False
    for x in p:
        if x.bit_count() <= 2 and all(y == x or not x & y for y in p):
            return reject(n - 1, d - 1, h + 1 - x.bit_count(), tuple(y for y in p if x != y))
    if len(p) > 5:
        return False
    # 按池隶属关系重新编号。未出现的项统一排在最后。
    labels = {}
    for i, x in enumerate(p):
        while x:
            bit = x & -x
            labels[bit] = labels.get(bit, 0) | (1 << i)
            x -= bit
    cols = sorted(labels.values())
    rows = [sum(1 << j for j, c in enumerate(cols) if (c >> i) & 1) for i in range(len(p))]
    return branch(n, d, h, tuple(sorted(rows)))


@cache
def branch(n, d, h, p):
    cells, terms = [(1 << n) - 1], [(0, 1)]
    for x in p:
        cells = [y for c in cells for y in (c & x, c & ~x) if y]
        terms += [(u | x, -s) for u, s in terms]
    choose = [comb(n - i, d) for i in range(n + 1)]

    def negative(q):
        return sum(s * choose[(q | u).bit_count()] for u, s in terms)

    z = negative(0)
    if z > 1 << h:
        return True
    if z <= h + 1 or (len(p) >= 4 and 3 * z < 2 * (1 << h)):
        return False
    half = 1 << (h - 1)

    def visit(start, q):
        for i in range(start, len(cells)):
            c, r = cells[i], q
            while c:
                r |= c & -c
                c &= c - 1
                t = negative(r)
                if t == 0 or z - t > half:
                    break
                if t <= half and t < z:
                    no = (n - r.bit_count(), d, h - 1, tuple(x & ~r for x in p))
                    yes = (n, d, h - 1, p + (r,))
                    for child in ((no, yes) if 2 * t >= z else (yes, no)):
                        if reject(*child):
                            break
                    else:
                        return False
                    if child == yes:  # 阳性支过难，r 的超集也都过难。
                        break
                if not visit(i + 1, r):
                    return False
        return True

    return visit(0, 0)


if __name__ == "__main__":
    for n, d, h in [(24, 7, 20), (25, 8, 22), (26, 8, 22), (26, 9, 24), (27, 9, 24)]:
        if not reject(n, d, h):
            raise SystemExit(f"Unresolved M({n},{d}) at height {h}")
        print(f"M({n},{d}) >= {h + 1}")
    print(branch.cache_info().currsize, "cached states")
