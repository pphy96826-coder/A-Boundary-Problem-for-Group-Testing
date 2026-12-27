"""Check the 14-symbol upper bound using the supplied 511 short pools.

Only the standard library is needed. Every row is an actual assignment,
encoded by placing a one at bit 3*i+x_i. A previously decoded coordinate
may be omitted from all rows if no future test uses it.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path


def require(test):
    if not test:
        raise ArithmeticError("verification failed")


def item(i, x):
    return 1 << (3*i+x)


def load_pools():
    words = Path(__file__).with_name("pools.txt").read_text(encoding="ascii").split()
    require(len(words) == 511)
    return [None] + [int(x, 16) for x in words]


def check_finish(rows, height):
    """Find a genuine balanced OR tree, or reject the certificate."""
    require(0 < len(rows) <= 1 << height)
    require(len(set(rows)) == len(rows))
    columns = []
    for j in range(42):
        column = sum(1 << i for i,row in enumerate(rows) if row & (1 << j))
        if column:
            columns.append(column)

    @cache
    def tree(active, left):
        n = active.bit_count()
        if n == 1:
            return True
        if left == 0 or n > 1 << left:
            return False
        # Each different restricted column still denotes one physical item.
        pieces = {active & c for c in columns} - {0, active}
        pieces = sorted(pieces, key=lambda c: (abs(2*c.bit_count()-n), c))
        seen = set()
        for width in (1, 2, 3):
            for choice in combinations(pieces, width):
                positive = 0
                for c in choice:
                    positive |= c
                if abs(2*positive.bit_count() - n) > 1:
                    continue
                if positive in seen:
                    continue
                negative = active ^ positive
                seen.update((positive, negative))
                if tree(positive, left-1) and tree(negative, left-1):
                    return True
        return False

    answer = tree((1 << len(rows))-1, height)
    tree.cache_clear()
    require(answer)


def verify():
    pools = load_pools()
    counts = Counter()

    def visit(j, i, rows, decoded, left):
        require(rows and left >= 0)
        if i == 14:
            require(512 <= j < 1024)
            check_finish(rows, left)
            counts["final groups"] += 1
            counts["final rows"] += len(rows)
            return len(rows)
        require(1 <= j < 512)
        pool = pools[j]
        require(0 <= pool < item(i, 0) and pool.bit_count() <= 2)
        require(not pool & decoded)
        # The actual test contains this pool and the new item (i,2).
        selected = [x for x in rows if x & pool]
        unselected = [x for x in rows if not x & pool]
        require(unselected and left >= 2)
        # On a negative answer the new coordinate is 0 or 1.
        # A singleton resolves it, and the two continuations are identical.
        solved = 7 << (3*i)
        n = visit(2*j, i+1, unselected, decoded | solved, left-2)
        # On a positive answer the new coordinate is 2, or the old pool hit.
        yes = [x | item(i,2) for x in rows]
        yes += [x | item(i,a) for x in selected for a in (0,1)]
        p = visit(2*j+1, i+1, yes, decoded, left-1)
        total = 2*n + p
        require(total == len(rows)*3**(14-i))
        return total

    # Each of the first three outcomes is positive.
    rows = [sum(item(i,x) for i,x in enumerate(row))
            for row in product(range(3), repeat=5)
            if 0 in row[:2] and 0 in row[2:4]
            and (row[0] == 1 or row[2] == 1 or row[4] == 0)]
    require(len(rows) == 43)
    core = visit(1, 5, rows, 0, 20)
    require(core == 43*3**9 and counts["final groups"] == 512)

    # Verify each of the three earlier exits by disjoint products. The
    # small factors are checked here by the same physical OR enumeration.
    trits = range(3)

    def block(length, valid, h):
        xs = [sum(item(i,x) for i,x in enumerate(word))
              for word in product(trits, repeat=length) if valid(word)]
        check_finish(xs, h)
        return len(xs)

    # Three trits in five tests require a first 5:4 split. Verify its
    # children explicitly, since check_finish uses only balanced splits.
    pair_yes = block(3, lambda a: 0 in a[:2], 4)
    pair_no = block(3, lambda a: 0 not in a[:2], 4)
    four = block(2, lambda a: 0 in a and a[0] != 1, 2)
    require((pair_yes, pair_no, four) == (15, 12, 4))
    require(pair_yes + pair_no == 3**3)
    # First negative. Two binary coordinates and four packets of three.
    require(1 + 2 + 4*5 == 23)
    first = 4*3**12
    # Second negative. Two binary coordinates, a positive pair with a
    # fresh trit, and three packets of three.
    require(2 + 2 + 4 + 3*5 == 23)
    second = 4*pair_yes*3**9
    # Third negative. Two four-point factors, one binary coordinate
    # and three packets of three.
    require(3 + 2*2 + 1 + 3*5 == 23)
    third = four**2 * 2 * 3**9
    require(first + second + third + core == 3**14)
    require(2**22 < 3**14 <= 2**23)
    print("Verified 23 tests of size at most three on all", 3**14, "inputs.")
    print("Three-positive branch:", core, "inputs,", counts["final groups"],
          "terminal families,", counts["final rows"], "rows before binary replication.")


if __name__ == "__main__":
    verify()
