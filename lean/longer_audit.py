"""Audit the kernel lower-bound rows for 28 and 31 items.

Run with Python 3.10+ in the Lean project directory.
    python3 longer_audit.py
    python3 longer_audit.py --row w909
    python3 longer_audit.py --row s1944

This optional cross-check reads only the text of the declarations.
It recomputes counts by ordinary inclusion-exclusion, without table
lookups. It disregards the two query-search hints in each declaration.
All rows are checked independently by Lean, whose proof is definitive.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import re

HEX = r'0x[0-9a-fA-F]+'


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


def decode(x, shift=71):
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
        rules.append((q, (x >> 29) & 16383, small(x >> 43), digits(x >> shift, n)))
        x >>= shift + 5*n
    return (n, d, h, p), rules



def read_rows(path, prefix):
    sources = sorted(path.glob('*.lean'))
    require(bool(sources), ('missing source', path))
    rows = {}
    pattern = rf'theorem {prefix}(\d+) : Stamp ({HEX}) :=\s*([^\n]+)'
    for src in sources:
        data = src.read_text(encoding='utf-8')
        found = re.findall(pattern, data)
        require(len(found) == data.count('\ntheorem '), ('unparsed theorem', src))
        for number, header, term in found:
            i = int(number)
            require(i not in rows, ('repeated theorem', prefix, i))
            rows[i] = int(header, 16), term
    return [rows[i] for i in range(len(rows))]


def check_reference(state, term, ten, boundary):
    n, d, h, pools = state
    ordinary = re.search(r'HHW\.Boundary\.Kernel\.notSolvable_(\d+)_(\d+)_(\d+)', term)
    direct = re.search(r'HHW\.Longer\.Rows\.s(\d+)\.fact', term)
    if direct is not None:
        base = ten[int(direct.group(1))]
        if '@hhw_step ' in term:
            require(d < n and h < n-1 and h >= 2 and d >= 1 and not pools, 'invalid lift')
            require(base == (n-1, d-1, h-2, []), 'lift source')
        else:
            require(base == state, 'ten source')
    else:
        require(ordinary is not None, 'unrecognized reference')
        key = tuple(map(int, ordinary.groups()))
        require(key in boundary and not pools, 'missing ordinary premise')
        if '@pair_step ' in term:
            # Pair strategy: a negative leaves n-1 items, a positive costs two tests.
            require(n >= 3 and key == (n+1, d+1, max(n-1, h+2)), 'pair reduction')
        else:
            require(key == state[:3], 'boundary source')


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


def verify(i, header, term, prior, prefix, ten, boundary):
    shift = 66 if prefix == 'b' else 71
    state, blank = decode(header, shift)
    n, d, h, pools = state
    require(not blank and 0 < d < n and 0 <= h < n-1, 'bad state')
    require(all(0 < p < 1 << n for p in pools), 'bad pool')
    if term.startswith('⟨'):
        require(prefix == 'w', 'unexpected reference')
        check_reference(state, term, ten, boundary)
        return state, 0, 0, 0
    pattern = (rf'(?:useRow|useMany|useProfile \d+) ({HEX}) ({HEX}) '
               rf'(?:0|{HEX}) (?:0|{HEX}) (.*) \(by decide \+kernel\)')
    match = re.fullmatch(pattern, term)
    require(match is not None and int(match.group(1),16) == header, 'header mismatch')
    row, rules = decode(int(match.group(2),16), shift)
    require(row == state, 'body mismatch')
    letter = 's' if prefix == 'b' else prefix
    deps = [int(k) for k in re.findall(rf'link {letter}(\d+)', match.group(3))]
    require(all(k < i for k in deps), 'future theorem')
    for q, k, cuts, labels in rules:
        require(0 <= k < len(deps), 'missing dependency')
        check_rule(state, prior[deps[k]], q, cuts, labels)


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



def show(prefix, i, data):
    header, term = data[i]
    state, _ = decode(header)
    n, d, h, pools = state
    print(f'{prefix}{i}  n {n}  d {d}  budget {h}  pools', [list(indices(p)) for p in pools])
    if term.startswith('⟨'):
        print(term)
        return
    raw = int(re.findall(HEX, term)[1], 16)
    _, rules = decode(raw)
    deps = [int(k) for k in re.findall(rf'link {prefix}(\d+)', term)]
    for q, k, cuts, labels in rules:
        ref = deps[k]
        src, _ = decode(data[ref][0])
        length = src[0] + len(cuts)
        print(' positive' if q > 0 else ' negative', list(indices(abs(q))),
              'uses', f'{prefix}{ref}', 'cuts', cuts, 'labels', labels[:length])


def audit(path, prefix, ten=(), boundary=()):
    data = read_rows(path, 's' if prefix == 'b' else prefix)
    prior = []
    rules = vectors = visited = refs = 0
    for i, (header, term) in enumerate(data):
        try:
            state, nr, nv, ne = verify(i, header, term, prior, prefix, ten, boundary)
        except Exception as e:
            raise ValueError(f'failed {prefix}{i}') from e
        prior.append(state)
        rules += nr
        vectors += nv
        visited += ne
        refs += term.startswith('⟨')
    print(f'{prefix}  {len(prior)} rows  {refs} earlier results  {rules} witnesses  '
          f'{visited} of {vectors} query classes examined')
    return prior


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, default=Path('.'))
    parser.add_argument('--row')
    args = parser.parse_args()
    path = args.root / 'Longer'
    if args.row:
        require(re.fullmatch(r'[sw]\d+', args.row), 'expected sNNN or wNNN')
        letter = args.row[0]
        data = read_rows(path / ('Rows' if letter == 's' else 'ElevenRows'), letter)
        show(letter, int(args.row[1:]), data)
        return
    eight = audit(args.root / 'Boundary' / 'Rows', 'b')
    boundary = {state[:3] for state in eight if not state[3]}
    ten = audit(path / 'Rows', 's')
    require(ten[-1] == (28, 9, 25, []), '28 goal missing')
    eleven = audit(path / 'ElevenRows', 'w', ten, boundary)
    require(eleven[-1] == (31, 10, 28, []), '31 goal missing')
    print('PASS   M(28,9) >= 26   M(31,10) >= 29')


if __name__ == '__main__':
    main()
