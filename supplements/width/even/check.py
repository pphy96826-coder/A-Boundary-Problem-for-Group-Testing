"""Replay the width-three trees for n = 3*d + 4, 1 <= d <= 7."""
from itertools import combinations
from pathlib import Path
import lzma
import math
import struct

def check(d, raw):
    n, h = 3 * d + 4, 3 * d
    count = math.comb(n, d)
    if len(raw) != 4 * (2 * count - 1):
        raise ValueError('Unexpected tree size')
    masks = iter(struct.iter_unpack('<I', raw))
    inputs = [sum(1 << i for i in bad) for bad in combinations(range(n), d)]

    def replay(family, depth):
        q, = next(masks)
        if not q:
            if len(family) != 1:
                raise ValueError('Leaf does not identify its input')
            return depth, 0, 0, 0
        width = q.bit_count()
        if depth >= h or q >= 1 << n or width > 3:
            raise ValueError('Invalid query')
        no = [x for x in family if not x & q]
        yes = [x for x in family if x & q]
        if not no or not yes:
            raise ValueError('Empty branch')
        a = replay(no, depth + 1)
        b = replay(yes, depth + 1)
        return (max(a[0], b[0]), max(width, a[1], b[1]),
                (width == 3) + max(a[2], b[2]), max(a[3], (width == 3) + b[3]))

    height, width, triples, positive = replay(inputs, 0)
    if next(masks, None) is not None:
        raise ValueError('Trailing nodes')
    print(f'n={n} d={d} inputs={count} height={height} width={width} '
          f'triples={triples} positive_triples={positive}')
    return count

if __name__ == '__main__':
    archive = Path(__file__).with_name('trees.xz')
    with lzma.open(archive, 'rb') as stream:
        total = sum(check(d, stream.read(4 * (2 * math.comb(3*d + 4, d) - 1)))
                    for d in range(1, 8))
        if stream.read(1):
            raise ValueError('Trailing data')
    print(f'Verified {total} inputs')
