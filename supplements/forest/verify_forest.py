"""Reproduce the finite checks in forest.tex with Python 3.10 or newer.
The checked positive trees are read from forest.xz. Every test mask is
replayed on the full surviving family. The negative checks use no file.
"""
from functools import lru_cache
from itertools import combinations, product
from lzma import open as lzopen
from pathlib import Path
from struct import unpack


def inputs(d, k, m):
    n = 3*d - 2
    # Enumerate the anchored component using its two possible tail values.
    anchored = []
    def grow(i, mask, prev):
        count = mask.bit_count()
        if count + k-1 > d:
            return
        if i == m:
            anchored.append(mask)
            return
        x = 1 << (3*k+i)
        if prev:
            grow(i+1, mask, False)
        grow(i+1, mask | x, True)
    for triple in range(1, 8):
        grow(0, triple, bool(triple & 1))

    # Every additional triple must be hit. Every other item is free.
    free = tuple(1 << i for i in range(3*k+m, n))
    def extend(i, mask):
        need = d-mask.bit_count()
        if need < k-i or need > 3*(k-i)+len(free):
            return
        if i == k:
            for v in combinations(free, need):
                yield mask | sum(v)
            return
        for triple in range(1, 8):
            yield from extend(i+1, mask | (triple << (3*i)))
    for start in anchored:
        yield from extend(1, start)


def anomalous(t, m, f):
    k = t + m
    for extra in range(k + f):
        units = []
        for i in range(k):
            masks = []
            for w in range(1, 8):
                for x in range(2 if i < m else 1):
                    if i < m and not (w & 1 or x):
                        continue
                    if w.bit_count() + x == 1 + (extra == i):
                        masks.append((w << (3*i)) | (x << (3*k+i)))
            units.append(masks)
        free = (extra == k) << (3*k+m)
        for v in product(*units):
            yield free | sum(v)


def row_cases():
    for d in (7, 8):
        n = 3*d - 2
        for k in range(1, d):
            for m in range(min(3*(d-k)-2, 2*(d-k)+1)+1):
                if d == 8 and (k, m) not in {(6, 2), (7, 0)}:
                    continue
                b = 2 if (d, k, m) == (7, 6, 0) else 1
                name = f'b{b}_d{d}_k{k}_m{m}'
                yield name, n, n-k-m, b, list(inputs(d, k, m))


def decode(read, n, height, budget, words):
    q, = unpack('<I', read(4))
    assert words and height >= 0 and budget >= 0 and q < (1 << n)
    if q == 0:
        assert len(words) == 1
        return
    yes, no = [], []
    for w in words:
        (yes if w & q else no).append(w)
    rest = budget - (q.bit_count() > 2)
    decode(read, n, height-1, rest, no)
    decode(read, n, height-1, rest, yes)


def pair_feasible(records, n, height):
    # Each bit in a column refers to one candidate defective set.
    columns = [sum(1 << i for i, s in enumerate(records) if s >> j & 1)
               for j in range(n)]
    queries = tuple(set(columns + [x | y for x, y in combinations(columns, 2)]))

    @lru_cache(None)
    def solve(mask, h):
        count = mask.bit_count()
        if count <= h+1:
            # At most count-1 separating singletons are sufficient.
            return True
        if count > 1 << h:
            return False
        half = 1 << (h-1)
        candidates = set()
        for q in queries:
            a = mask & q
            b = mask ^ a
            size = a.bit_count()
            if not a or not b or not (count-half <= size <= half):
                continue
            if 2*size < count:
                size, a, b = count-size, b, a
            candidates.add((size, a, b))
        return any(solve(a, h-1) and solve(b, h-1)
                   for _, a, b in sorted(candidates))

    return solve((1 << len(records))-1, height)


def pair_cases():
    for t, u, f, h in [(6, 0, 0, 13), (4, 1, 1, 10)]:
        words = list(anomalous(t, u, f))
        assert len(words) == len(set(words)) == (t+5*u+f)*3**t
        yield 3*t+4*u+f, h, words


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    for k in (3, 4, 5):
        records = [s for s in anomalous(k, 0, 0) if s & 9]
        assert not pair_feasible(records, 3*k, 2*k)
        print('Positive first pair excluded for', k, 'triples,', len(records), 'inputs')
    with lzopen(Path(__file__).with_name('forest.xz'), 'rb') as src:
        for n, height, words in pair_cases():
            decode(src.read, n, height, 0, words)
            print('Verified pair tree with height', height, 'on', len(words), 'inputs')
        trees = total = 0
        for name, n, height, budget, words in row_cases():
            decode(src.read, n, height, budget, words)
            total += len(words)
            trees += 1
        assert not src.read(1)
    print(trees, 'row trees and', total, 'inputs verified with allowance checks')
