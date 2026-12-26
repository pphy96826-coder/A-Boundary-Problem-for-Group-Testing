"""Exhaustive local check for Exact adaptive pair testing. Python >= 3.10.

Run without -O. Each predicate is a bit mask of the alternatives it hits.
No tree search, imported certificates or third-party libraries are needed.
"""
from functools import cache
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run without -O")

A = {1: 0, 2: 3, 3: 5, 4: 6, 5: 7, 7: 8, 10: 9}
P = {((3, 1), (5, 2)): 9, ((5, 2), (5, 2)): 11}
EMPTY = -100  # A bound on an impossible restriction, below every valid weight.


@cache
def plain(n):
    return max((w for j, w in A.items() if j <= n), default=EMPTY)


def shapes():
    # Yield weight, full support, unary predicates, full subrectangles.
    for n, w in A.items():
        yield w, (1 << n) - 1, range(1 << n), []
    for ((m, a), (n, b)), w in P.items():
        cells = [(i, j) for i in range(m) for j in range(n) if i < a or j < b]
        full = (1 << len(cells)) - 1

        def masks(axis, size):
            return {sum(1 << k for k, xy in enumerate(cells) if s >> xy[axis] & 1):
                    s.bit_count() for s in range(1 << size)}

        row, col = masks(0, m), masks(1, n)
        def lines(grid, masks):
            return tuple(t & grid for t in masks if masks[t] == 1 and t & grid)

        rects = [(x & y, lines(x & y, row), lines(x & y, col))
                 for x, r in row.items() for y, c in col.items()
                 if r and c and (x & y).bit_count() == r*c]
        yield w, full, row.keys() | col.keys(), rects


def profiles(w, full, masks, rects):
    # Retain either arbitrary alternatives or a full product. A rectangle
    # lies in the support exactly when all its cells survive.
    @cache
    def keep(mask):
        best = w if mask == full else plain(mask.bit_count())
        return max([best] + [plain(len(r)) + plain(len(c)) for grid, r, c in rects
                            if grid & mask == grid])

    # For A, every possible OR is already a unary mask. For P, enumerate
    # all ORs, including predicates on two different coordinates.
    inside = {x | y for x in masks for y in masks} if rects else masks
    for hit in inside:
        assert max(keep(hit), keep(full ^ hit)) >= w - 3
        # A larger test has the same possible local OR masks: one arbitrary
        # predicate, or the union of a row predicate and a column predicate.
        assert max(keep(hit) + 3, keep(full ^ hit) + 2) >= w

    for hit in masks:
        if hit:
            assert keep(hit) >= w - 9
        # A test with an ordinary partner can force this predicate positive,
        # or spend one unit on the ordinary partner and two here.
        assert max(keep(hit) + 3, keep(full ^ hit) + 2) >= w
        # (number of alternatives, number hit, independent weight).
        parts = {(full.bit_count(), hit.bit_count(), 0)}
        for grid, rows, cols in rects:
            for lines, others in [(rows, cols), (cols, rows)]:
                if all((hit & line) in (0, line) for line in lines):
                    reached = sum((hit & line) == line for line in lines)
                    parts.add((len(lines), reached, plain(len(others))))
        yield w, keep(hit), keep(full ^ hit), tuple(sorted(parts))


def mixed(first, second):
    w, yes, no, forms = first
    v, pos, neg, others = second
    goal = w + v - 3
    if max(yes + v, w + pos, no + neg) >= goal:
        return True
    # Keep independent factors while merging the two tested coordinates.
    for (m, a, rest), (n, b, extra) in product(forms, others):
        count = m*n - (m-a)*(n-b)
        kind = tuple(sorted(((m, a), (n, b))))
        if rest + extra + max(plain(count), P.get(kind, EMPTY)) >= goal:
            return True
    return False


def path(x, y, z):
    # True answers to each query are the corresponding membership events.
    def split():
        return (y == 0, x == 0 if y == 0 else y == 1)

    if x != 0 and y != 0:
        return (False, x == 1, y == 1, z == 0, z == 1)
    if x != 1 and z != 0:
        return (True, False, *split(), z == 1)
    if x == 1:
        return (True, True, True, z == 0, z == 1)
    return (True, True, False, *split())


families = list(shapes())
types = sorted(set(row for shape in families for row in profiles(*shape)))
for left, right in combinations_with_replacement(types, 2):
    assert mixed(left, right), (left, right)
paths = {path(*word) for word in product(range(3), repeat=3)}
assert len(paths) == 27 and all(len(p) == 5 for p in paths)
print(f"PASS. {len(families)} component types, {len(types)} predicate profiles,"
      f" {len(types)*(len(types)+1)//2} profile pairs, 27 triple assignments.")
