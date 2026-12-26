"""Independently check a finite lower-bound proof for (27,9) and (27,10).
Only three facts about trees are used: leaf capacity, symmetry and
compression of an isolated positive pair. This file reads no upper bounds.
"""
from itertools import product, permutations
from math import comb
from pathlib import Path
from collections import defaultdict

known = set()
checked = 0

def columns(row):
    masks = defaultdict(int)
    for i,p in enumerate(row):
        while p:
            b = p & -p
            masks[b] |= 1 << i
            p ^= b
    return masks

def key(n,d,h,row):
    cols = columns(row)
    if len(cols) > n:
        raise ValueError('extra items')
    return n,d,h,tuple(sorted(cols.values()))

def established(n,d,h,row):
    # Remove redundant pools, then remove forced items and compress pairs.
    pools = {p for p in row if not any(q != p and q & p == q for q in row)}
    for p in tuple(pools):
        if p.bit_count() in (1,2) and all(x==p or not x&p for x in pools):
            n -= 1
            d -= 1
            h -= p.bit_count()-1
            pools.remove(p)
    if not 0 <= d < n or h < 0 or 0 in pools:
        return False
    if key(n,d,h,pools) in known:
        return True
    # The compressed child may already exceed its leaf budget.
    unions = [(0,1)]
    for a in pools:
        unions += [(u|a,-v) for u,v in unions]
    return sum(v*comb(n-u.bit_count(),d) for u,v in unions) > (1 << h)

def check(n,d,h,row,rules):
    global checked
    if not 0 < d < n or h < 1 or any(q<=0 or q>=1<<n for q in row):
        raise ValueError('invalid state')
    terms = [(0,1)]
    for x in row:
        terms = terms + [(u|x,-sign) for u,sign in terms]
    choose = [comb(n-j,d) for j in range(n+1)]
    def no(q):
        return sum(sign * choose[(u|q).bit_count()] for u,sign in terms)

    count, half = no(0), 1 << (h-1)
    if count < 2:
        raise ValueError('trivial or infeasible state')
    neg, pos = [], []
    for r in rules:
        q = abs(r)
        if not 0 < q < 1<<n or not 0 < no(q) < count:
            raise ValueError('bad witness')
        if r < 0:
            ok = established(n-q.bit_count(),d,h-1,[x & ~q for x in row])
            neg.append(q)
        else:
            ok = established(n,d,h-1,row+[q])
            pos.append(q)
        if not ok:
            raise ValueError(('unproved child',r))

    # Every vector of counts from the membership classes: no limit on pool size.
    groups = defaultdict(list)
    cols = columns(row)
    for i in range(n):
        bit = 1 << i
        groups[cols[bit]].append(bit)
    choices = [[sum(g[:j]) for j in range(len(g)+1)] for g in groups.values()]
    for selected in product(*choices):
        q = sum(selected)
        checked += 1
        if any(a & q == a for a in pos) or any(b & q == q for b in neg):
            continue
        t = no(q)
        if 0 < t < count and max(t,count-t) <= half:
            raise ValueError(('uncovered pool',q))
    for order in permutations(row):
        known.add(key(n,d,h,order))

if __name__ == '__main__':
    lines = Path(__file__).with_name('lower27.txt').read_text().splitlines()
    for i,line in enumerate(lines,1):
        n,d,h,k,*data = map(int,line.split())
        if not 0 <= k <= len(data):
            raise ValueError('invalid pool count')
        try:
            check(n,d,h,data[:k],data[k:])
        except ValueError as e:
            raise ValueError((i,line)) from e
    for d,h in [(9,24),(10,25)]:
        if key(27,d,h,[]) not in known:
            raise ValueError('missing root')
        print(f'PASS M(27,{d}) >= {h+1}')
    print(len(lines),'rows,',checked,'query count vectors including empty selections')
