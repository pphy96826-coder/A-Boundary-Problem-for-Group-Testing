"""Translate a complete preorder decision tree into proof programs.
The code generator is not trusted. The emitted results are checked in Lean.
Run from the root of the Lean project with Python 3.10 or newer.
"""
from pathlib import Path
import sys, array, gzip
from dataclasses import dataclass
def bits(u):
    while u:
        b=u&-u
        yield b
        u-=b
def answer(d,u,p):
    if d==0:
        return 0 if not p else None
    if p:
        for b in bits(p[0]&u):
            w=answer(d-1,u^b,[x for x in p if not (x&b)])
            if w is not None:
                return w|b
    return None
def read(name):
    data=array.array('I')
    with gzip.open(name,'rb') as f:
        data.frombytes(f.read())
    if sys.byteorder=='big':data.byteswap()
    assert data.itemsize==4
    return data
@dataclass
class Plan:
    context:tuple
    op:str
    args:tuple=()
    kids:tuple=()
    def __post_init__(self):
        self.size=1+sum(x.size for x in self.kids)
        self.depth=1+max([x.depth for x in self.kids]or[0])
    def walk(self):
        yield self
        for child in self.kids:
            yield from child.walk()
    def term(self):
        if self.op=='done':return '.done'
        return '(.'+self.op+''.join(' '+str(a) for a in self.args)+''.join(' '+x.term() for x in self.kids)+')'
    def goal(self):
        b,u,d,h,p=self.context
        return f'goal {b} {u} {d} {h} {list(p)}'
def build(data,b,d,h):
    def skip(i):
        k=1
        while k:
            k+=1 if data[i] else -1
            i+=1
        return i
    def walk(idx,u,d,h,ps):
        n=u.bit_count()
        state=(b,u,d,h,ps)
        if h>=n-1 or 2*h+3>=n+3*d or d==0:
            return Plan(state,'done'),skip(idx)
        p=tuple(sorted(set(x&u for x in ps)))
        p=tuple(x for x in p if all(x==y or x&y!=y for y in p))
        assert d>0 and h>=0 and 0 not in p
        for s in p:
            if s.bit_count()==1:
                child,j=walk(idx,u^s,d-1,h,tuple(x for x in ps if not (x&s)))
                return Plan(state,'pin',(s.bit_length()-1,),(child,)),j
        if not data[idx]:
            w=answer(d,u,p)
            assert w is not None
            return Plan(state,'answer',(w,)),idx+1
        q=data[idx]&u
        assert q
        if q.bit_count()==1:
            for s in p:
                if q&s and s.bit_count()==2 and sum(bool(y&s) for y in p)==1:
                    child,j=walk(skip(idx+1),u^q,d-1,h-1,tuple(x for x in ps if not (s&x)))
                    return Plan(state,'pair',(q.bit_length()-1,(q^s).bit_length()-1),(child,)),j
        no,j=walk(idx+1,u^q,d,h-1,ps)
        yes,k=walk(j,u,d,h-1,(q,)+ps)
        return Plan(state,'ask',(q,),(no,yes)),k
    p,j=walk(0,(1<<b)-1,d,h,())
    assert j==len(data)
    return p

header='''import Upper.Program

namespace HHW.Upper
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
'''
