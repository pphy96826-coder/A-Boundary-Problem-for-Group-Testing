"""Audit two positive-triple continuations on 29 labels without using the search."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import lzma
import struct


def inputs(k):
    # At least one defective per triple, exactly nine across all labels.
    def fill(j, need, mask):
        if j == k:
            for free in combinations(range(3*k, 29), need):
                yield mask | sum(1 << i for i in free)
            return
        for bits in range(1, 8):
            left = need - bits.bit_count()
            if left >= k - j - 1:
                yield from fill(j+1, left, mask | (bits << (3*j)))
    return list(fill(0, 9, 0))


def verify(k, source):
    family = inputs(k)
    count = sum((-1)**i * comb(k, i) * comb(29-3*i, 9) for i in range(k+1))
    if len(family) != count or len(set(family)) != count:
        raise ValueError("wrong input family")
    profile = Counter()

    def replay(rows, depth, total, positive):
        q, = struct.unpack("<I", source.read(4))
        if q == 0:
            if len(rows) != 1:
                raise ValueError("ambiguous leaf")
            profile[depth, total, positive] += 1
            return
        size = q.bit_count()
        if q >= 1 << 29 or size > 3 or depth >= 26-k:
            raise ValueError(f"invalid query {q} at depth {depth}")
        no = [x for x in rows if x & q == 0]
        if not no or len(no) == len(rows):
            raise ValueError("constant test")
        yes = [x for x in rows if x & q]
        replay(no, depth+1, total+(size == 3), positive)
        replay(yes, depth+1, total+(size == 3), positive+(size == 3))

    replay(family, 0, 0, 0)
    if sum(profile.values()) != count:
        raise ValueError("incorrect leaf count")
    worst = tuple(map(max, zip(*profile)))
    print(f"k={k} inputs={count} maxima={worst}")
    return count


def main():
    with lzma.open(Path(__file__).with_name("nine.xz")) as source:
        total = sum(verify(k, source) for k in [7, 8])
        if source.read(1):
            raise ValueError("trailing data")
    print(f"verified {total} conditional inputs")


if __name__ == "__main__":
    main()
