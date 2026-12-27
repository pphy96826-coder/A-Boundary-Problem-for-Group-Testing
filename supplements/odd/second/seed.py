"""Independent OR-test lower-bound verification for 20 and 23 items.
The suggested witnesses were extracted from the Boundary Lean project.
Each proof only needs this file and its own text hints.
"""
from ast import literal_eval
from math import comb
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError('Assertions are required')

def verify(path,root):
    proved=[]
    witnesses=0
    for line in path.read_text().splitlines():
        n,d,h,A,W=literal_eval(line)
        assert 0<d<n<=root[0] and 0<=h<n-1 and all(0<x<1<<n for x in A)
        # The witness of a positive query works on all its supersets.
        # The witness of a negative query works on all its subsets.
        yes=[];no=[]
        for q,idx,cuts,labels in W:
            assert 0<=idx<len(proved) and -(1<<n)<q<1<<n
            m,e,t,P=proved[idx]
            P=P.copy()
            for k in cuts:
                x=1<<m
                assert 0<=k<=m
                if k:
                    y=1<<(k-1)
                    assert not any(p&y for p in P)
                    x|=y
                    t+=1
                m+=1;e+=1
                P.append(x)
            assert len(labels)==len(set(labels))==m
            assert all(0<=j<n for j in labels)
            assert d==e and h==t+1
            if q>0:yes.append(q)
            else:
                assert all(not ((-q)>>j&1) for j in labels)
                no.append(-q)
            B=[sum(1<<j for i,j in enumerate(labels) if p>>i&1)for p in P]
            for a in A+([q]if q>0 else []):
                assert any(b&a==b for b in B)
            witnesses+=1
        # Count exact layers by inclusion and exclusion.
        terms=[(0,1)]
        for a in A:
            terms.extend([(x|a,-c)for x,c in terms])
        def neg(q):
            return sum(c*comb(n-(x|q).bit_count(),d) for x,c in terms)
        tot=neg(0)
        assert tot>=2
        if tot<=1<<h:
            assert h>=1
            half=1<<(h-1)
            # Exchangeable items have identical incidence in every marked pool.
            classes={}
            for i in range(n):
                sig=tuple(a>>i&1 for a in A)
                classes[sig]=classes.get(sig,0)|(1<<i)
            C=sorted(classes.values(),key=int.bit_count,reverse=True)
            def visit(q,j):
                if any(x&q==x for x in yes):return
                a=neg(q)
                if tot-a>half:return
                assert a>half or any(x&q==q for x in no),(len(proved),q)
                for i in range(j,len(C)):
                    left=C[i];r=q
                    while left:
                        r|=left&-left;left&=left-1
                        visit(r,i+1)
            visit(0,0)
        proved.append((n,d,h,A))
    assert proved[-1]==(*root,[])
    print('M(%d,%d) > %d. Verified %d records and %d witnesses.'%(*root,len(proved),witnesses))
    return proved
