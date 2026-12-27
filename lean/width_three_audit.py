"""Independently check the numerical certificate for the three-item width cap.

Run from the Lean project with Python 3.10 or later.

    python3 width_three_audit.py
    python3 width_three_audit.py --row t22106

The input is the text of Budget/WidthThreeRows and the headers of Boundary/Rows.
The optional one-row check treats previous rows as premises. The full check
examines each local implication, taking the unconditional boundary stamps
as known. It recomputes counts by inclusion-exclusion and ignores both
packed interval hints and the finite-difference tables used by Lean.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import comb
from pathlib import Path
import re

HEX = r'0x[0-9a-fA-F]+'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask -= x


def digits(code, n):
    return [(code >> (5*i)) & 31 for i in range(n)]


def bitset(xs):
    mask = 0
    for x in xs:
        require(not (mask >> x & 1), 'duplicate label')
        mask |= 1 << x
    return mask


def pool(word):
    k = word & 7
    if k <= 5:
        return bitset(digits(word >> 3, k))
    return (word >> 3) & ((1 << 26)-1)


@dataclass(frozen=True)
class State:
    n: int
    d: int
    h: int
    b: int
    p: tuple


@dataclass(frozen=True)
class Rule:
    positive: bool
    charged: bool
    q: int
    ref: int
    cuts: list
    labels: list


def state(code, boundary=False):
    n, d, h = digits(code, 3)
    k = (code >> 15) & 15
    if boundary:
        return State(n, d, h, 8, tuple(pool(code >> (25+28*i)) for i in range(k)))
    return State(n, d, h, (code >> 29) & 31, tuple(pool(code >> (34+29*i)) for i in range(k)))


def rules(s, code, dependencies):
    k = len(s.p)
    w = (code >> 19) & 1023
    code >>= 34+29*k
    used = set()
    out = []
    for i in range(w):
        pos, paid = bool(code & 1), bool(code & 2)
        j = (code >> 31) & 4095
        require(j < len(dependencies), 'missing premise')
        used.add(j)
        z = (code >> 43) & 15
        require(z <= 8, 'cut field overrun')
        out.append(Rule(pos, paid, pool(code >> 2), dependencies[j],
                        digits(code >> 47, z), digits(code >> 87, s.n)))
        code >>= 87 + 5*s.n
    require(used == set(range(len(dependencies))), 'unused premise')
    return out


def read_rows(folder, boundary):
    files = sorted(folder.glob('*.lean'))
    require(files, f'no rows in {folder}')
    label = 's' if boundary else 't'
    width = '' if boundary else '3 '
    pat = re.compile(rf'theorem {label}(\d+) : Stamp {width}({HEX}) :=\s*([^\n]+)')
    found = {}
    for path in files:
        text = path.read_text(encoding='utf-8')
        results = pat.findall(text)
        require(len(results) == text.count('\ntheorem '), f'unparsed declaration in {path}')
        for j, code, term in results:
            i, val = int(j), int(code, 16)
            require(i not in found, f'duplicate {label}{i}')
            found[i] = (state(val, boundary), term)
    return [found[i] for i in range(len(found))]


def pair_limit(n, d):
    return min(n-1, (n+3*d)//2-1)


def numeric(n, d, h, b):
    return (1 <= d <= 8 and d < n <= 27 and
            (h < min(n-1, 3*d-1) or
             (d <= 7 and 3*d+2 <= n and h < 3*d) or
             (b < d and h < pair_limit(n, d)) or
             (1 << h) < comb(n, d)))


def check_rule(s, base, r, direct):
    n, d, h = base.n, base.d, base.h
    require(max(0, s.b-int(r.charged)) <= base.b, 'insufficient remaining budget')
    p = list(base.p)
    for k in r.cuts:
        edge = 1 << n
        if k:
            a = 1 << (k-1)
            require(k <= n and all(not x & a for x in p), 'pair representative in use')
            edge |= a
            h += 1
        n += 1
        d += 1
        p.append(edge)
    require(n <= s.n and d == s.d and h == s.h-int(not direct), 'bad expanded dimensions')
    used = bitset(r.labels[:n])
    require(used < 1 << s.n, 'label out of range')
    if not r.positive:
        require(not r.q & used, 'removed label retained')
    mapped = [bitset(r.labels[x] for x in bits(edge)) for edge in p]
    targets = s.p + ((r.q,) if r.positive else ())
    for edge in targets:
        require(any(x & edge == x for x in mapped), 'missing positive constraint')


def check_cover(s, ws, detail):
    # Equal incidence columns form one interchangeable class. Within a
    # class, a canonical query takes a prefix. We enumerate whole classes
    # at once, processing larger classes first.
    coefficients = {0: 1}
    for edge in s.p:
        for a, k in list(coefficients.items()):
            u = a | edge
            coefficients[u] = coefficients.get(u, 0)-k
        coefficients = {u: k for u, k in coefficients.items() if k}
    terms = tuple(coefficients.items())
    choose = [comb(s.n-j, s.d) for j in range(s.n+1)]

    @lru_cache(None)
    def no(q):
        return sum(k*choose[(u | q).bit_count()] for u, k in terms)

    total = no(0)
    if detail:
        print(f'{total} feasible sets at height {s.h}, budget {s.b}')
    if total > 1 << s.h:
        return 'capacity', 0
    require(total > 1 and s.h > 0, 'unproved terminal state')
    half = 1 << (s.h-1)
    classes = {}
    for x in range(s.n):
        pattern = tuple(bool(edge >> x & 1) for edge in s.p)
        classes[pattern] = classes.get(pattern, 0) | 1 << x
    order = sorted(classes.values(), key=int.bit_count, reverse=True)
    yes = [(r.q, r.charged) for r in ws if r.positive]
    neg = [(r.q, r.charged) for r in ws if not r.positive]
    nodes = 0

    def walk(i, low, high):
        nonlocal nodes
        nodes += 1
        large = low.bit_count() >= 3
        if low.bit_count() > 3:
            return
        if any((large or not paid) and q & low == q for q, paid in yes):
            return
        if any((large or not paid) and q & high == high for q, paid in neg):
            return
        if no(low) == 0 or total-no(low) > half:
            return
        if no(high) == total or no(high) > half:
            return
        require(i < len(order), f'uncovered query {list(bits(low))}')
        cell = order[i]
        while True:
            walk(i+1, low, high ^ cell)
            if not cell or low.bit_count() >= 3:
                break
            x = cell & -cell
            low |= x
            cell ^= x

    walk(0, 0, (1 << s.n)-1)
    no.cache_clear()
    return 'split', nodes


def check(i, rows, boundary, detail):
    s, term = rows[i]
    require(0 < s.d < s.n <= 26 and s.h < s.n-1 and s.b == 23, 'bad dimensions')
    require(all(0 < q < 1 << s.n for q in s.p), 'bad pool')
    if detail:
        print(f't{i}', s)
        print('positive pools', [list(bits(q)) for q in s.p])
    src = re.fullmatch(
        r'⟨fun x => HHW\.Boundary\.Speed\.Rows\.s(\d+)\.fact \(Tree\.forget \(CappedTree\.forget x\)\)⟩', term)
    if src:
        j = int(src.group(1))
        require(State(s.n,s.d,s.h,8,s.p) == boundary[j][0], f'mismatched boundary stamp s{j}')
        return 'boundary', 0, 0
    if term == 'ordinary rfl (by decide +kernel)':
        require(not s.p and numeric(s.n, s.d, s.h, s.b), 'invalid ordinary bound')
        return 'ordinary', 0, 0
    if term == 'marked (by decide +kernel)':
        require(len(s.p) == 1 and numeric(s.n, s.d, s.h+1, s.b+1), 'bad marked premise')
        m = s.n-s.p[0].bit_count()
        require(m <= s.d or pair_limit(m, s.d) <= s.h, 'negative too costly')
        return 'marked', 0, 0
    pattern = rf'(reuse|useRow|useFast \d+) ({HEX}) (.*) \(by decide \+kernel\)'
    match = re.fullmatch(pattern, term)
    require(match is not None, 'unparsed application')
    method, code, tail = match.groups()
    record = int(code, 16)
    require(state(record) == s, 'state mismatch')
    deps = [int(x) for x in re.findall(r'link t(\d+)', tail)]
    require(all(j < i for j in deps), 'forward reference')
    ws = rules(s, record, deps)
    if method.startswith('useFast'):
        suffix = s.p[int(method.split()[-1]):]
        used = 0
        require(len(suffix) <= 8, 'too many independent pools')
        for q in suffix:
            require(not q & used and q.bit_count() <= 3, 'invalid independent suffix')
            used |= q
    direct = method == 'reuse'
    if direct:
        require(len(ws) == 1 and not ws[0].positive and not ws[0].charged, 'invalid direct rule')
    for r in ws:
        if detail:
            sign = 'positive' if r.positive else 'negative'
            print(f'{sign} {list(bits(r.q))}, charge {int(r.charged)}, t{r.ref}, cuts {r.cuts}')
        check_rule(s, rows[r.ref][0], r, direct)
    if direct:
        return 'direct', 1, 0
    kind, nodes = check_cover(s, ws, detail)
    return kind, len(ws), nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--row', help='one row, e.g. t22106')
    args = parser.parse_args()
    boundary = read_rows(args.root/'Boundary/Rows', True)
    rows = read_rows(args.root/'Budget/WidthThreeRows', False)
    require(rows[-1][0] == State(26, 8, 23, 23, ()), 'wrong root')
    indices = range(len(rows)) if args.row is None else [int(args.row.removeprefix('t'))]
    totals = Counter()
    for i in indices:
        try:
            kind, count, nodes = check(i, rows, boundary, args.row is not None)
        except Exception as err:
            raise ValueError(f't{i}: {err}') from err
        totals[kind] += 1
        totals['rules'] += count
        totals['intervals'] += nodes
    print(f'Checked {len(indices)} rows', dict(totals))


if __name__ == '__main__':
    main()
