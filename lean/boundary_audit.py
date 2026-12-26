"""Display and independently check the finite lower-bound records.

Usage from the Lean project directory
    python3 boundary_audit.py
    python3 boundary_audit.py --row 3684

This script uses only the Python 3.10+ standard library. Its output is
informational. Lean proves soundness and checks the proof independently.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import re

HEX = r'0x[0-9a-fA-F]+'
TARGETS = [(3*i, i, 3*i-2) for i in range(1, 9)] + [
    (23, 7, 20), (24, 7, 20), (25, 8, 22), (26, 9, 24)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digits(x, size):
    return [(x >> (5*i)) & 31 for i in range(size)]


def small(x):
    return digits(x >> 3, x & 7)


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def bitset(xs):
    out = 0
    for x in xs:
        require(out >> x & 1 == 0, 'duplicate label')
        out |= 1 << x
    return out


def short_pool(x):
    return bitset(small(x))


def decode(x):
    n, d, h = digits(x, 3)
    k, w = (x >> 15) & 15, (x >> 19) & 63
    x >>= 25
    p = [short_pool(x >> (28*i)) for i in range(k)]
    x >>= 28*k
    rules = []
    for _ in range(w):
        q = short_pool(x >> 1)
        require(not (x & 1) or q != 0, 'empty positive query')
        if not (x & 1):
            q = -q
        rules.append((q, (x >> 29) & 16383, small(x >> 43), digits(x >> 66, n)))
        x >>= 66 + 5*n
    return (n, d, h, p), rules


def read_data(path):
    code = path.read_text(encoding='utf-8')
    blocks = dict(re.findall(r'private def (block\d+) : List Nat := \[([^\]]*)\]', code))
    order = re.search(r'def records : List Nat :=\s*\[([^\]]*)\]\.flatten', code)
    require(order is not None, 'no record list')
    return [int(tag, 16) for name in order.group(1).split(',')
            for tag in re.findall(HEX, blocks[name.strip()])]


def read_proofs(path):
    out = {}
    pattern = (rf'theorem s(\d+) : Stamp ({HEX}) :=\s*'
               rf'useRow ({HEX}) ({HEX}) (0|{HEX}) (0|{HEX}) (.*?) \(by decide \+kernel\)')
    for source in path.glob('R*.lean'):
        for i, h, hh, r, left, right, links in re.findall(pattern, source.read_text(encoding='utf-8')):
            i = int(i)
            require(i not in out and h == hh, 'duplicate or mismatched theorem')
            refs = [int(j) for j in re.findall(r'link s(\d+)', links)]
            require(all(j < i for j in refs), 'future theorem')
            out[i] = (int(h, 16), int(r, 16), int(left, 16), int(right, 16), refs)
    return out


def unpack_proof(i, proof):
    header, body, _, _, refs = proof
    st, rules = decode(body)
    require(st == decode(header)[0], 'claim encoding differs')
    n, _, _, pools = st
    x = body
    for j, (_, local, _, _) in enumerate(rules):
        require(local < len(refs), 'invalid local reference')
        back = i - 1 - refs[local]
        require(0 <= back < 16384, 'invalid expanded reference')
        shift = 25 + 28*len(pools) + (66+5*n)*j + 29
        x ^= (local ^ back) << shift
    return x


def check_rule(state, prior, q, cuts, labels):
    n, d, h, pools = state
    m, e, t, p = prior
    p = list(p)
    for k in cuts:
        pool = 1 << m
        if k:
            key = 1 << (k-1)
            require(k <= m and all(not (key & z) for z in p), 'invalid isolated pair')
            pool |= key
            t += 1
        p.append(pool)
        e += 1
        m += 1
    require(m <= n and (e, t) == (d, h-1), 'wrong budget')
    used = bitset(labels[:m])
    require(used < 1 << n, 'label out of range')
    if q < 0:
        require(used & -q == 0, 'negative query retained')
    image = [bitset(labels[j] for j in indices(z)) for z in p]
    for a in (pools + [q] if q > 0 else pools):
        require(any(z & a == z for z in image), 'missing positive constraint')


def verify(i, x, prior, proof=None):
    state, rules = decode(x)
    n, d, h, pools = state
    require(0 < d < n and 0 <= h < n-1, 'bad state')
    require(all(0 < p < 1 << n for p in pools), 'bad pool')
    if proof is not None:
        header, body, left, right, refs = proof
        st, local = decode(body)
        require(st == state == decode(header)[0], 'different claims')
        require(len(local) == len(rules), 'different rule counts')
    for j, (q, back, cuts, labels) in enumerate(rules):
        require(back < i, 'invalid reference')
        ref = i - 1 - back
        if proof is not None:
            v, a, c, f = local[j]
            require(a < len(refs) and (v, refs[a], c, f) == (q, ref, cuts, labels), 'different rule')
        check_rule(state, prior[ref], q, cuts, labels)

    terms = [(0, 1)]
    for a in pools:
        terms += [(u | a, -s) for u, s in terms]
    choose = [comb(n-k, d) for k in range(n+1)]

    @lru_cache(None)
    def negative(q):
        return sum(s * choose[(q | u).bit_count()] for u, s in terms)

    z = negative(0)
    if z > 1 << h:
        return state, len(rules), 0, 0
    require(h > 0, 'ambiguous zero-depth row')
    half = 1 << (h-1)
    groups = defaultdict(int)
    for a in range(n):
        groups[tuple((p >> a) & 1 for p in pools)] |= 1 << a
    cells = sorted(groups.values(), key=int.bit_count, reverse=True)
    vectors = prod(1 + c.bit_count() for c in cells)
    pos = [q for q, *_ in rules if q > 0]
    neg = [-q for q, *_ in rules if q <= 0]
    examined = 0

    def enumerate_classes(start, q):
        nonlocal examined
        examined += 1
        if any(q & p == p for p in pos):
            return
        count = negative(q)
        if z-count > half:
            return
        require(count > half or any(q & p == q for p in neg), ('uncovered query', q))
        for j in range(start, len(cells)):
            x, t = cells[j], q
            while x:
                a = x & -x
                t |= a
                x ^= a
                enumerate_classes(j+1, t)

    enumerate_classes(0, 0)
    return state, len(rules), vectors, examined


def display(records, i):
    state, rules = decode(records[i])
    n, d, h, pools = state
    print('row', i, 'n', n, 'd', d, 'budget', h, 'positive pools', [list(indices(p)) for p in pools])
    for q, back, cuts, labels in rules:
        ref = i-1-back
        src, _ = decode(records[ref])
        length = src[0] + len(cuts)
        print(' positive' if q > 0 else ' negative', list(indices(abs(q))),
              'uses row', ref, 'cuts', cuts, 'labels', labels[:length])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path('.'))
    parser.add_argument('--row', type=int)
    args = parser.parse_args()
    path = args.root / 'Boundary'
    data = path / 'Data.lean'
    proofs = read_proofs(path / 'Rows')
    if data.exists():
        records = read_data(data)
    else:
        require(proofs, 'neither Data.lean nor kernel witness declarations found')
        records = [unpack_proof(i, proofs[i]) for i in range(len(proofs))]
    if args.row is not None:
        display(records, args.row)
        return
    if proofs:
        require(len(proofs) == len(records), 'different certificate lengths')
    prior, discovered = [], {}
    rules = vectors = examined = 0
    for i, x in enumerate(records):
        try:
            state, m, v, e = verify(i, x, prior, proofs[i] if proofs else None)
        except Exception as error:
            raise ValueError(('row', i, error)) from error
        prior.append(state)
        rules += m
        vectors += v
        examined += e
        if not state[3] and state[:3] in TARGETS:
            discovered[state[:3]] = i
    for key in TARGETS:
        require(key in discovered, ('missing goal', key))
        n, d, h = key
        print(f'M({n},{d}) >= {h+1}   row {discovered[key]}')
    print('PASS', len(records), 'entries,', rules, 'rules,', examined, 'visited of', vectors,
          'canonical queries,', len(proofs),
          'matching kernel rows' if data.exists() else 'kernel rows')


if __name__ == '__main__':
    main()
