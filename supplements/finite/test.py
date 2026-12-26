"""Regression tests for the finite lower-bound checker. No external packages."""

from functools import lru_cache
from unittest import TestCase, main
from unittest.mock import patch

import verify as v


def candidates(n, d, k, E):
    """Directly enumerate exact-layer candidates on a small labelled set."""
    masks = [7 << (3 * j) for j in range(k)]
    offset = 3 * k
    for e in E:
        masks.extend(r << offset for r in e)
        offset += max(e).bit_length()
    assert offset <= n
    return tuple(x for x in range(1 << n) if x.bit_count() == d and all(r & x for r in masks))


@lru_cache(None)
def solves(n, cand, t):
    """Exact minimax by testing every OR pool, without any reductions."""
    if not cand:
        return True
    if t < 0 or len(cand) > 1 << t:
        return False
    if len(cand) == 1:
        return True
    for q in range(1, 1 << n):
        pos = tuple(x for x in cand if x & q)
        if not pos or len(pos) == len(cand):
            continue
        neg = tuple(x for x in cand if not x & q)
        if solves(n, pos, t - 1) and solves(n, neg, t - 1):
            return True
    return False


def exact_lower(n, d, k, E, t):
    return not solves(n, candidates(n, d, k, E), t)


class Regression(TestCase):
    def test_four_items(self):
        # Previously an incorrect pin could make this false certificate pass.
        state = (4, 1, 0, ((15,),), 2)
        outcomes = {(bool(3 & x), bool(5 & x)) for x in candidates(*state[:4])}
        self.assertEqual(len(outcomes), 4)
        with patch.object(v, "allowed", {state}), patch.object(v, "checked", set()):
            with self.assertRaises(AssertionError) as failure:
                v.impossible(*state)
            self.assertEqual(failure.exception.args[0][0], state)
            self.assertEqual(failure.exception.args[0][1][0], 2)
        self.assertFalse(v.stack)

    def test_pinned_child(self):
        self.assertEqual(v.pin_child((15,), 1, 4, 1, 0, ((15,),), 2), (3, 0, 0, (), 1))
        # The pin removes one mark and leaves an isolated pair to compress.
        self.assertEqual(v.pin_child((3, 6), 1, 6, 3, 0, ((3, 6),), 5), (4, 1, 0, (), 3))
        # Pinning the shared item instead removes both marks.
        self.assertEqual(v.pin_child((3, 6), 2, 6, 3, 0, ((3, 6),), 5), (5, 2, 0, (), 4))

    def test_parity_count(self):
        for a, b in [((1, 2), (3, 5, 7)), ((0, 1, 0, 4), (1,)), ((2,), (0, 4, 1))]:
            for d in range(v.MAX_D + 1):
                count = sum(
                    x * y
                    for i, x in enumerate(a)
                    for j, y in enumerate(b)
                    if i + j <= d and (d - i - j) % 2 == 0
                )
                self.assertEqual(v.coefficient(a, b, d), count)

    def test_small_trees(self):
        # Use actual solvability for recursive calls and let the checker try
        # to rule out a tree at its true minimum height.
        inputs = [(n, 0, ()) for n in range(2, 7)]
        inputs += [(n, 1, ()) for n in range(3, 7)]
        inputs += [
            (4, 0, ((15,),)),
            (5, 0, ((3, 6),)),
            (5, 0, ((7, 9),)),
            (6, 2, ()),
            (6, 0, (v.SPOOL,)),
            (6, 0, (v.OPOOL,)),
            (6, 0, (v.TPOOL,)),
        ]
        with patch.object(v, "impossible", exact_lower):
            for n, k, E in inputs:
                for d in range(1, n):
                    family = candidates(n, d, k, E)
                    if len(family) < 2:
                        continue
                    h = next(t for t in range(n) if solves(n, family, t))
                    state = n, d, k, E, h
                    self.assertFalse(v.bound(*state), state)
                    self.assertIsNotNone(next(v.ways(*state), None), state)


if __name__ == "__main__":
    main()
