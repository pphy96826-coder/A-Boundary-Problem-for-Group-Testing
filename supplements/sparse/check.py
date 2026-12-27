#!/usr/bin/env python3
"""Replay the constructive bound for adaptive tests of size at most three.

All choices of pools use only public parameters and answers returned by
ask().  The input mask is held by the caller, which audits all resources.
"""

import argparse
from itertools import combinations
from math import comb
from random import Random


def pair_cost(n, d):
    if d in (0, n):
        return 0
    return min(n - 1, (n + 3 * d) // 2 - 1)


def bound(n, d, b, z):
    pairs = pair_cost(n, d)
    if min(b, z) < d:
        return pairs
    return min(pairs, max(2 * d + (n - 2) // 3, (n + 4 * d - b - 3) // 2))


def recover(n, d, b, z, ask):
    """Output a mask of defectives. Labels at least n are public good items."""

    def choose(x, y):
        return (x, y) if ask(x) else (y, x)

    def triples(blocks):
        # Each block contains exactly one defective.
        mask = 0
        for x, y, w in blocks:
            hit = x if ask(x) else choose(y, w)[0]
            mask |= 1 << hit
        return mask

    def pairs(U, d):
        if d == 0:
            return 0
        if d == len(U):
            return sum(1 << i for i in U)
        if len(U) <= 3 * d:
            i = U[0]
            if ask(i):
                return (1 << i) | pairs(U[1:], d - 1)
            return pairs(U[1:], d)
        x, y = U[:2]
        if not ask(x, y):
            return pairs(U[2:], d)
        hit, other = choose(x, y)
        return (1 << hit) | pairs((other,) + U[2:], d - 1)

    def path(U, d, blocks, P=()):
        k, m = len(blocks), len(P)
        assert k < d and len(U) + 3 * k + m == 3 * d + 1
        assert m <= 2 * (d - k)
        if k == 0:
            assert m == 0
            return pairs(U, d)
        a, x, y = blocks[0]
        if m == 2 * (d - k):
            # The first alternate pair and the distinguished triple share
            # a positive edge.  The four local possibilities cost two tests.
            if ask(a):
                left, right = a, choose(P[0], P[1])[0]
            else:
                left, right = choose(x, y)[0], P[0]
            mask = (1 << left) | (1 << right) | triples(blocks[1:])
            for j in range(2, m, 2):
                mask |= 1 << choose(P[j], P[j + 1])[0]
            return mask
        u = U[0]
        if ask(P[-1] if m else a, u):
            return path(U[1:], d, blocks, P + (u,))
        if m >= 2:
            return (1 << P[-2]) | path(U[1:], d - 1, blocks, P[:-2])
        if m == 1:
            return (1 << a) | path((x, y) + U[1:], d - 1, blocks[1:])
        hit, other = choose(x, y)
        return (1 << hit) | path((other,) + U[1:], d - 1, blocks[1:])

    def solve(U, d):
        size = len(U)
        if bound(size, d, b, z) == pair_cost(size, d):
            return pairs(U, d)
        if size > 3 * b + 4:
            # Remove two excess labels per negative pair.
            x, y = U[:2]
            if not ask(x, y):
                return solve(U[2:], d)
            hit, other = choose(x, y)
            return (1 << hit) | solve((other,) + U[2:], d - 1)
        allowance = (size - 2) // 3
        assert d <= allowance <= b and d <= z
        U += tuple(range(n, n + 3 * allowance + 4 - size))
        blocks = ()
        negatives_left = allowance - d + 1
        while len(blocks) < d:
            pool, U = U[:3], U[3:]
            if ask(*pool):
                blocks += (pool,)
            else:
                negatives_left -= 1
                if not negatives_left:
                    return path(U, d, blocks)
        return triples(blocks)

    return solve(tuple(range(n)), d)


def audit(n, d, b, z, inputs, exhaustive):
    maxima = (0, 0, 0)
    limit = bound(n, d, b, z)
    seen = 0
    for bad in inputs:
        seen += 1
        truth = sum(1 << i for i in bad)
        depth = total = positive = queried = 0

        def ask(*labels):
            nonlocal depth, total, positive, queried
            assert 1 <= len(labels) <= 3 and len(labels) == len(set(labels))
            pool = 0
            for i in labels:
                assert 0 <= i < n + 3
                if i < n:
                    pool |= 1 << i
            if not pool:  # This query concerns only known good labels.
                return False
            answer = bool(pool & truth)
            depth += 1
            if pool.bit_count() == 3:
                assert not pool & queried
                queried |= pool
                total += 1
                positive += answer
            return answer

        found = recover(n, d, b, z, ask)
        assert found == truth, (n, d, b, z, bad, found)
        assert depth <= limit and total <= b and positive <= z, (
            n, d, b, z, bad, depth, total, positive, limit)
        maxima = (max(maxima[0], depth), max(maxima[1], total), max(maxima[2], positive))
    if exhaustive:
        assert seen == comb(n, d)
        if d <= 8:
            assert maxima[0] == limit, (n, d, b, z, limit, maxima)
    return seen, maxima


def main():
    if not __debug__:
        raise SystemExit("Run without -O so the audit checks are enabled.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--through", type=int, default=6, choices=range(1, 10),
                     help="exhaustively check the anchors (3d+4,d) through this count")
    cli.add_argument("--case", type=int, nargs=4, metavar=("N", "D", "B", "Z"),
                     help="instead exhaustively check this one case")
    args = cli.parse_args()
    if args.case:
        n, d, b, z = args.case
        if not 1 <= d < n or min(b, z) < 0:
            cli.error("require 1 <= D < N and nonnegative allowances")
        count, maxima = audit(n, d, b, z, combinations(range(n), d), True)
        print(f"inputs={count} bound={bound(n,d,b,z)} maxima={maxima}")
        return
    small = 0
    for n in range(2, 12):
        for d in range(1, n):
            for b in range(5):
                for z in range(4):
                    small += audit(n, d, b, z, combinations(range(n), d), True)[0]
    print(f"small instances with allowances, exhaustive inputs={small}", flush=True)
    count = 0
    for d in range(1, args.through + 1):
        n = 3 * d + 4
        seen, maxima = audit(n, d, d, d, combinations(range(n), d), True)
        count += seen
        print(f"n={n} d={d} inputs={seen} maxima={maxima}", flush=True)
    print(f"anchors, exhaustive inputs={count}", flush=True)
    rng = Random(291703)
    for _ in range(2000):
        d = rng.randint(1, 50)
        n = rng.randint(d + 1, 6 * d + 30)
        b = rng.randint(d - 1, n // 3 + d)
        z = rng.choice((d - 1, d, d + 5))
        audit(n, d, b, z, [rng.sample(range(n), d)], False)
    print("randomized checks=2000, seed=291703")


if __name__ == "__main__":
    main()
