"""Execute the strategy without seeing the defective set.

Examples:
 python3 play.py 9  1 2 3 4 5 6 7 8 27
 python3 play.py 40 --random 17
 python3 play.py 9 --manual
The first positional argument is d. By default n = 3d.
"""
import argparse
import gzip
import random
import sys
from array import array
from functools import lru_cache
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent

@lru_cache(maxsize=2)
def tree(d):
    name = 'tree26.bin.gz' if d == 8 else f'seed/seed{d}.bin.gz'
    a = array('I')
    if a.itemsize != 4:
        raise RuntimeError('requires 32-bit unsigned int')
    a.frombytes(gzip.decompress((HERE / name).read_bytes()))
    if sys.byteorder != 'little':
        a.byteswap()
    return a

def small(items, d, ask):
    # Interpret the full tree with selected coordinates fixed to good.
    # Attribute 0 is a virtual good sample. Resolve the leaf from the
    # recorded tests only, independently of the oracle.
    words = tree(d)
    live = sum(1 << j for j, x in enumerate(items) if x)
    known_good, positives = 0, []
    i = 0
    while words[i]:
        q = words[i] & live & ~known_good
        i += 1
        pool = [x for j,x in enumerate(items) if q >> j & 1]
        if not pool or not ask(pool):
            known_good |= q
        else:
            positives.append(q)
            # Skip the negative subtree, counting still-open slots.
            slots = 1
            while slots:
                slots += 1 if words[i] else -1
                i += 1
    eligible = [j for j,x in enumerate(items) if x and not (known_good >> j & 1)]
    answer = None
    for indices in combinations(eligible, d):
        mask = sum(1 << j for j in indices)
        if all(mask & q for q in positives):
            if answer is not None:
                raise ValueError('ambiguous leaf')
            answer = [items[j] for j in indices]
    if answer is None:
        raise ValueError('inconsistent observations')
    return answer

def solve(n, d, oracle):
    """Return the defective item labels and query count. oracle(pool) gives a bool."""
    if not 0 < d < n or n-d < 17:
        raise ValueError('requires 0 < d < n and n-d >= 17')
    budget = min(n-1, (n-d+1)//2 + 2*d-2)
    items = list(range(1,n+1))
    if (n-d) % 2:
        items.insert(0,0)
    found, count = [], 0
    def ask(pool):
        nonlocal count
        if not pool:
            return False
        count += 1
        if count > budget:
            raise ValueError('depth bound exceeded')
        return bool(oracle(tuple(pool)))

    while d:
        k = (len(items)-d)//2
        if d >= k+1:
            real = [a for a in items if a]
            for i,a in enumerate(real):
                if d == 0:
                    break
                if d == len(real)-i:
                    found.extend(real[i:])
                    d = 0
                    break
                if ask([a]):
                    d -= 1
                    found.append(a)
            if d:
                raise ValueError('inconsistent observations')
            break
        if k == 9 and d <= 8:
            found.extend(small(items, d, ask))
            break
        b = items.pop()
        a = items.pop()
        if not ask([x for x in (a,b) if x]):
            continue
        if ask([b] if b else []):
            found.append(b)
            items.append(a)
        else:
            if not a:
                raise ValueError('inconsistent observations')
            found.append(a)
            items.append(0)
        d -= 1
    return sorted(found),count

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d',type=int)
    parser.add_argument('bad',type=int,nargs='*')
    parser.add_argument('-n',type=int)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--random',type=int,help='seed for a random case')
    mode.add_argument('--manual',action='store_true',help='enter test results')
    args=parser.parse_args()
    n=args.n if args.n is not None else 3*args.d
    if not 0 < args.d < n or n-args.d < 17:
        parser.error('requires 0 < d < n and n-d >= 17')
    if args.bad and (args.manual or args.random is not None):
        parser.error('choose one mode')
    if args.random is not None:
        args.bad=random.Random(args.random).sample(range(1,n+1),args.d)
    hidden=set(args.bad)
    if not args.manual and not (len(hidden)==len(args.bad)==args.d and min(hidden)>=1 and max(hidden)<=n):
        parser.error('supply d distinct labels in 1..n, --random SEED or --manual')
    history=[]
    def response(pool):
        if args.manual:
            s=''
            while s not in ('+','-'):
                s=input(f'{len(history)+1:3d}  {pool}  (+/-) ').strip()
            value=(s=='+')
        else:
            value=not hidden.isdisjoint(pool)
            print(f'{len(history)+1:3d}  {pool}  {"+" if value else "-"}')
        history.append((pool,value))
        return value
    answer,cost=solve(n,args.d,response)
    solution=set(answer)
    if len(solution)!=args.d or not all((not solution.isdisjoint(p))==v for p,v in history):
        raise ValueError('inconsistent observations')
    if not args.manual and solution!=hidden:
        raise ValueError('incorrect output')
    print('Defectives',*answer)
    print('Tests',cost,'individual worst case',n-1)
