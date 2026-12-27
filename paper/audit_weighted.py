"""Replay the weighted terminals of the 43-item certificate in Python 3.10+.

This audit checks the isolated-triple hypotheses, exact integer weights,
terminal inequalities and statistics reported in Section 8.3. Other row
proofs, and the derivation of the root, are checked separately by Lean.
"""
from __future__ import annotations

import argparse
import re
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path

ROW = re.compile(r'^theorem u([0-9]+) : Stamp (0x[0-9a-fA-F]+) :=\s*([^\n]+)', re.M)
RULE = re.compile(r'(byK|byJ) ([0-9]+)(?: ([0-9]+))? \(by decide \+kernel\)')


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def decode(word: int) -> tuple[int, int, int, list[tuple[int, ...]]]:
    n, d, h = word & 63, (word >> 6) & 31, (word >> 11) & 63
    length = (word >> 17) & 31
    require(((word >> 22) & 255) == 0, "expected a bare claim")
    pools = []
    word >>= 30
    for _ in range(length):
        pool = tuple((word >> (3 + 6*i)) & 63 for i in range(word & 7))
        pools.append(pool)
        word >>= 45
    require(word == 0, "extra bits in claim")
    return n, d, h, pools


def exterior(n: int, d: int, pools: list[tuple[int, ...]]) -> list[int]:
    """Direct inclusion-exclusion on the remaining n exterior labels."""
    # The original labels need not be contiguous after removing the triples.
    masks = [sum(1 << i for i in set(pool)) for pool in pools]
    factors: Counter[int] = Counter()
    for code in range(1 << len(masks)):
        avoid = 0
        for i, mask in enumerate(masks):
            if code & (1 << i):
                avoid |= mask
        factors[n - avoid.bit_count()] += (-1) ** code.bit_count()
    counts = [sum(c * comb(m, j) for m, c in factors.items()) for j in range(d+1)]
    require(min(counts) >= 0, "negative number of exterior inputs")
    for i in range(2, d+1):
        counts[i] += counts[i-2]
    return counts


def product(a: tuple[int, ...], b: tuple[int, ...], d: int) -> tuple[int, ...]:
    """Ordinary polynomial multiplication modulo X^(d+1)."""
    out = [0] * (d+1)
    for i, u in enumerate(a[:d+1]):
        for j, v in enumerate(b[:d+1-i]):
            out[i+j] += u*v
    return tuple(out)


@cache
def weights(k: int, d: int, e: int | None) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return coefficients through degree d of A^k and W_k."""
    ordinary = p = (1,) + (0,) * d
    triple = (0, 3, 3, 1)
    t = 3 if e is None else e
    for j in range(1, k+1):
        ordinary = product(triple, ordinary, d)
        lead = product(tuple((40+t) * x for x in triple), p, d)
        mixed = product((0, 120-t, 160, 40+t), p, d)
        plain = product((0, 120, 160, 40), p, d)
        w = []
        for i in range(d+1):
            value = min(lead[i], mixed[i])
            if e is not None:
                carry = lead[i-1] - w[i-1] if i else 0
                value = min(lead[i], plain[i], mixed[i] + carry)
            if ordinary[i] <= 2:
                value = min(value, 40**j * ordinary[i])
            w.append(value)
        p = tuple(w)
    return ordinary, p


def verify(word: int, k: int, e: int | None) -> tuple[int, int, int, int]:
    n, d, h, pools = decode(word)
    require(d < n <= 46 and d <= 15, "invalid parameters")
    require(0 <= k <= len(pools), "invalid number of isolated triples")
    require(e is None or 0 <= e <= 40, "injection parameter out of range")
    require(all(x < n for pool in pools for x in pool), "label out of range")
    marked = {x for pool in pools[:k] for x in pool}
    require(all(len(pool) == 3 for pool in pools[:k]) and len(marked) == 3*k,
            "the specified triples are not disjoint three-element sets")
    require(all(marked.isdisjoint(pool) for pool in pools[k:]),
            "triple meets an exterior pool")

    f = exterior(n - 3*k, d, pools[k:])

    def score(a: tuple[int, ...]) -> int:
        return sum(x * y for x, y in zip(a, reversed(f)))

    c, basic = weights(k, d, None)
    chosen = weights(k, d, e)[1]
    factor = 40**k
    require(score(chosen) > factor * (1 << h), "weighted inequality not strict")
    return score(c), score(basic) // factor, score(chosen) // factor, 1 << h


def audit(directory: Path) -> None:
    seen = set()
    methods: Counter[str] = Counter()
    examples = {}
    for path in sorted(directory.glob('R*.lean')):
        source = path.read_text(encoding="utf-8")
        rows = ROW.findall(source)
        require(len(rows) == source.count("theorem u"), f"{path} has an unreadable row")
        for row, word, proof in rows:
            index = int(row)
            require(index not in seen, f"duplicate row u{row}")
            seen.add(index)
            if proof.startswith(('certify ', '⟨')):
                continue
            match = RULE.fullmatch(proof)
            if not match:
                raise ValueError(f"unrecognized rule in u{row}")
            name, a, b = match.groups()
            require((name == 'byK') == (b is None), f"bad parameters in u{row}")
            k, e = (int(a), None) if b is None else (int(b), int(a))
            try:
                result = verify(int(word, 16), k, e)
            except ValueError as err:
                raise ValueError(f"u{row} failed. {err}") from err
            ordinary, basic, chosen, limit = result
            require(ordinary <= limit, f"u{row} already exceeds capacity by ordinary counting")
            require(e is None or basic < limit, f"u{row} does not need the injection")
            methods[name] += 1
            if index == 11401:
                examples[index] = result
    require(seen == set(range(14655)), "incomplete row index set")
    require(methods == {"byK": 3225, "byJ": 627}, "weighted row counts changed")
    require(examples.get(11401) == (1948617, 1957488, 2158038, 2097152),
            "example u11401 differs from the paper")
    print("PASS  3,225 basic and 627 injection inequalities")
    print("u11401  ordinary, floor(basic), floor(injection), capacity", examples[11401])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, nargs='?',
                        default=Path(__file__).resolve().parents[1] / 'lean' / 'Scale43' / 'Rows',
                        help="path to the Scale43/Rows directory")
    audit(parser.parse_args().directory)
