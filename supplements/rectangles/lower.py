"""Necessary conditions for arbitrary-arity rectangle decision trees.

Positive sizes are ordinary independent symbols.  -43 denotes the one
structured block 5 x 5 x 3 minus 4 x 4 x 2.  A false result proves a
lower bound. A true result makes no claim about the original problem.
"""
from functools import cache
from itertools import combinations_with_replacement, groupby, product
from math import prod

def shape_sizes():
    cells = [(x,y,z) for x,y,z in product(range(5),range(5),range(3))
             if x==0 or y==0 or z==0]
    return {sum((a>>x & 1) and (b>>y & 1) and (c>>z & 1) for x,y,z in cells)
            for a,b,c in product(range(32),range(32),range(8))}

shape=shape_sizes()

def reduced(t,h):
    return tuple(sorted(a for a in t if a not in (1,2))), h-t.count(2)

def size(t):
    return prod(map(abs,t))

def moves(t,h):
    # Miss sizes determine both relaxed successors up to permutations.
    patterns=[]
    for j,group in groupby(t):
        allowed=range(1,abs(j)+1)
        if j==-43: allowed=sorted(shape-{0})
        patterns.append(combinations_with_replacement(allowed,len(list(group))))
    total=size(t)
    cap=1<<(h-1)
    for blocks in product(*patterns):
        misses=sum(blocks,())
        if not total-cap <= prod(misses) <= cap: continue
        untouched=tuple(a for a,b in zip(t,misses) if abs(a)==b)
        touched=[(abs(a),b) for a,b in zip(t,misses) if abs(a)!=b]
        if not touched: continue
        selected=prod(a for a,b in touched)-prod(b for a,b in touched)
        if sorted(touched)==[(3,2),(5,4),(5,4)]: selected=-43
        negative=reduced(untouched+tuple(b for a,b in touched),h-1)
        positive=reduced(untouched+(selected,),h-1)
        yield touched,negative,positive

bad={}
@cache
def possible(t,h):
    if h<0 or size(t)>1<<h: return False
    # Safe early acceptance in a lower-bound search.
    if 5*t.count(3)+3*sum((abs(a)-1).bit_length() for a in t if a!=3)<=3*h:
        return True
    exits=[]
    for test,n,p in moves(t,h):
        if not possible(*n): exits.append((test,n))
        elif not possible(*p): exits.append((test,p))
        else:return True
    bad[t,h]=exits
    return False

if __name__=="__main__":
    if 43 not in shape or shape & {31,32,33}: raise ArithmeticError("shape")
    for s in range(14):
        if (5*s+2)//3!=(23*s+13)//14: raise ArithmeticError(("remainder",s))
    for r in range(1,19):
        target=(23*r+13)//14
        if possible((3,)*r,target-1): raise ArithmeticError(r)
    print("All lower bounds through eighteen verified.")
    print(len(bad),"nontrivial failures;",sum(map(len,bad.values())),"splits")
    from sys import argv
    if "--table" in argv:
        for (t,h),exits in sorted(bad.items(),key=lambda x:x[0][1]):
            print(t,h,'->',exits)
