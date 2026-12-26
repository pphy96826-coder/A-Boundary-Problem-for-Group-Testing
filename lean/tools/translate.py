from collections import Counter
from itertools import permutations
from math import comb

def labels(n, row):
    return [tuple((p>>i)&1 for p in row) for i in range(n)]

def key(n,d,h,row):
    return n,d,h,tuple(sorted(labels(n,row)))

def bits(x):
    return [i for i in range(x.bit_length()) if (x>>i)&1]

def build(lines):
    known={}
    stats=Counter()
    ans=[]
    for line in lines:
        n,d,h,k,*data=map(int,line.split())
        row=data[:k]; ws=[]
        for r in data[k:]:
            U=[i for i in range(n) if r>0 or not ((-r>>i)&1)]
            R=row+[r] if r>0 else [p&~(-r) for p in row]
            rem=sorted(p for p in set(R) if not any(p!=q and p&q==q for q in R))
            cuts=[]
            for p in rem.copy():
                if 1<=p.bit_count()<=2 and all(q==p or not p&q for q in rem):
                    cuts.append(bits(p))
                    rem.remove(p)
                    U.remove(cuts[-1][0])
            n1,d1,h1=len(U),d-len(cuts),h-1-sum(len(c)-1 for c in cuts)
            norm=[sum(1<<U.index(i) for i in bits(p)) for p in rem]
            lookup=key(n1,d1,h1,norm)
            if lookup in known:
                idx,R1=known[lookup]; kind='prior'
                src=labels(n1,R1); dst=labels(n1,norm)
                perm=[]
                for col in src:
                    j=dst.index(col)
                    perm.append(U[j]);dst[j]=None
            else:
                idx=len(ans);R1=norm;kind='capacity'
                terms=[(0,1)]
                for p in norm: terms+=[(m|p,-s) for m,s in terms]
                z=sum(s*comb(n1-u.bit_count(),d1) for u,s in terms)
                assert z>2**h1
                perm=U.copy()
                ans.append((n1,d1,h1,norm,[]))
                for order in permutations(norm):
                    known[key(n1,d1,h1,order)]=(idx,order)
            stats[(kind,tuple(map(len,cuts)))]+=1
            cuts1=[perm.index(c[1])+1 if len(c)==2 else 0 for c in cuts]
            perm+=[c[0] for c in cuts]
            ws.append((r,idx,cuts1,perm))
        idx=len(ans)
        ans.append((n,d,h,row,ws))
        for order in permutations(row):
            known[key(n,d,h,order)]=(idx,order)
    return stats,ans

def l(xs):
    return '['+', '.join(map(str, xs))+']'

def entry(i,row):
    n,d,h,pools,ws=row
    core='⟨'+str(n)+', '+str(d)+', '+str(h)+', '+l([l(bits(p)) for p in pools])+'⟩'
    def witness(w):
        q,ref,cuts,perm=w
        packed=sum(x << 5*j for j,x in enumerate(perm))
        return '⟨'+('true' if q>0 else 'false')+', '+l(bits(abs(q)))+', '+str(i-1-ref)+', '+l(cuts)+', '+hex(packed)+'⟩'
    return '⟨'+core+', ['+',\n     '.join(map(witness,ws))+']⟩'

def render(rows,block=24):
    yield 'import Lower.Checker\n'
    yield 'namespace HHW.Lower\n'
    yield '/- Generated from lower27.txt. Every witness carries its own relabeling.'
    yield '   Extra capacity rows make every reference explicit. The checker uses'
    yield '   no information about the generator or the source file. -/\n'
    names=[]
    for j in range(0,len(rows),block):
        names.append('rows'+str(j))
        yield 'private def '+names[-1]+' : List Entry := ['
        yield '  '+',\n  '.join(entry(i,r) for i,r in enumerate(rows[j:j+block],j))+']\n'
    yield 'def certificate : List Entry :='
    yield '  ['+', '.join(names)+'].flatten\n'
    yield 'end HHW.Lower'
