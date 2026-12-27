"""Finite zero-error OR-test lower bounds, Python 3.10 or newer.
All comparisons use integers. Input .cert files are untrusted hints.
The weighted leaf bounds and mask normalizer are adapted from verify_uniform32.py.
See README.md for the argument.
"""
from ast import literal_eval
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product
from operator import mul
from math import comb
from pathlib import Path
import subprocess, sys, seed
if not __debug__:
    raise RuntimeError("Assertions are required")
bc = int.bit_count
@lru_cache(maxsize=40000)
def conv(a,b):
    x=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                x[i+j]+=u*v
    return tuple(x)
@cache
def binom(f):
    return tuple(comb(f,i)for i in range(f+1))
@cache
def coeff(k,s):
    if k:return conv((0,3,3,1),coeff(k-1,s))
    if s:return conv((0,0,0,7,12,6,1),coeff(k,s-1))
    return (1,)
@cache
def pairs(i):
    if i:return conv((0,2,1),pairs(i-1))
    return (1,)

def minpoly(x,y):return tuple(min(i,j) for i,j in zip(x,y))
@cache
def W(k,e=54):
 if k==0:return (1,)
 z=W(k-1,e)
 A=conv((0,3*(1000+e),3*(1000+e),1000+e),z)
 B=conv((0,3000-e,4000,1000+e),z)
 return minpoly(A,B)[:-1]+(1000**k,)

@cache
def VS(s,e=333):
 if s==0:return (1,)
 z=VS(s-1,e)
 A=conv((0,0,0)+tuple(i*(1000+e) for i in (7,12,6,1)),z)
 B=conv((0,0,0,7000-e,16000,9000+e,1000+e),z)
 R=conv((0,0,0,8000,16000,8000,1333),z)
 return minpoly(minpoly(A,B),R)[:-1]+(1000**s,)
def polyadd(a,b,sg=1):
    L=max(len(a),len(b))
    x=list(a)+[0]*(L-len(a))
    for i,q0 in enumerate(b):x[i]+=sg*q0
    return tuple(x)
def checkfirst():
 # Use coefficients divided by the lowest power of X. K, S, O in order.
 a=(3,3,1);r=(7,12,6,1);o=(4,4,1)
 g=(2,1);h=(4,4,1);j=(3,1)
 u=(8000,16000,8000,1333);v=(6667,16000,9333,1333)
 z=(4000,4666,1000)
 def check(left,right,d):
  assert len(left)==len(right) and all(d*x>=y for x,y in zip(left,right)),(left,right,d)
 def two(x,y,b,c,w,t):
  check(polyadd(conv(x,y),conv(b,c),-1),conv(w,t),2*1000**2)
 check((8,24,24,8),u,1000)
 check((10,22,12,2),u,1000)
 check((6,6,2),z,1000)
 check((4,8,4),z,1000)
 two(r,r,h,h,u,u)
 two(r,o,h,j,v,z)
 check(polyadd(conv(conv(o,o),o),conv(conv(j,j),j),-1),conv(conv(z,z),z),2*1000**3)
 for e in [0,54,75,95]:
  q=(3000-e,4000,1000+e)
  check((4,6,2),q,1000)
  two(a,a,g,g,q,q)
  two(a,r,g,h,q,u)
  two(a,o,g,j,q,z)
 def mixed(A,G,L,U,c):
  D=c.denominator
  N=c.numerator
  unit=U[-1]
  check(A,tuple(D*u0 for u0 in U),N*unit)
  B=polyadd(A,G,-1)
  Y=polyadd(tuple(N*t for t in B),tuple((2*D-N)*t for t in L))
  check(Y,tuple(D*u0 for u0 in U),unit)
 mixed(o,j,(4,1),z,Fraction(4,3))
 mixed(conv(o,o),conv(j,j),conv((4,1),(4,1)),conv(z,z),Fraction(4,3))


def size(e):return max(e).bit_length()
@lru_cache(maxsize=13000)
def pol(e):
    n=size(e)
    terms={0:1}
    for r in e:
        z=terms.copy()
        for j,c in terms.items():z[r|j]=z.get(r|j,0)-c
        terms=z
    p=[0]*(n+1)
    for j,c in terms.items():p[n-bc(j)]+=c
    return tuple(sum(a*comb(q,k) for q,a in enumerate(p) if a)for k in range(n+1))
@lru_cache(maxsize=22000)
def poly(E):
 return pol(E[0]) if len(E)==1 else ((1,)if not E else conv(pol(E[0]),poly(E[1:])))
@lru_cache(maxsize=60000)
def raw(n,d,k,E):
 f=n-3*k-sum(size(e)for e in E)
 if d<0 or d>n or f<0 or k<0:return 0
 return coefficient(conv(coeff(k,0),poly(E)),binom(f),d)
# All occurrences of coefficient now count d,d-2,... simultaneously.
# Only the extraction changes. Generating polynomials themselves stay unchanged.
@lru_cache(maxsize=30000)
def even_prefix(poly):
    x=list(poly[:17])
    x.extend([0]*(17-len(x)))
    for i in range(2,17):
        x[i]+=x[i-2]
    return tuple(x)
def coefficient(a,b,index):
    if index<0:return 0
    assert index<=16
    return sum(map(mul,a,even_prefix(b)[index::-1]))
SPOOL=(3,12,21,48)
OPOOL=(6,11,12)
TPOOL=(3,5,6)
def stronger(e):
 if len(e)%2 and len(e)>=3 and size(e)==len(e):
  if all(w.bit_count()==2 for w in e) and all(sum((w>>i)&1 for w in e)==2 for i in range(size(e))):
   # degree two, min total >= ceil(n/2), connected not needed
   u=pol(e)
   # only for genuine cycles -- check minimum for every tested position
   w=tuple(2*x*i//size(e) for i,x in enumerate(u))[:-1]+(1,)
   if all(all(y>=x for x,y in zip(w,r)) for r in forced(e)):
    return w
 if e==OPOOL or len(e)==3 and size(e)==4 and tuple(sorted(t.bit_count()for t in e))==(2,2,3) and pol(e)==(0,0,4,4,1):
  # Check O configuration by exact isomorphism
  r=[t for t in e if t.bit_count()==2]
  v=next(t for t in e if t.bit_count()==3)
  if (r[0]&r[1]).bit_count()==1 and not v&(r[0]&r[1]):
   return (0,0,4000,4666,1000)
 return pol(e)
@cache
def forced(e):
 n=size(e)
 r=[[0]*(n+1)for i in range(n)]
 for x in range(1<<n):
  if all(x&v for v in e):
   for i in range(n):
    if (x>>i)&1:r[i][x.bit_count()]+=2
 return tuple(map(tuple,r))
stronger=cache(stronger)
@lru_cache(maxsize=22000)
def extraw(E):
 if not E:return (1,)
 return conv(stronger(E[0]),extraw(E[1:]))
@cache
def WU(k):
    # Integer coefficients scaled by 1000^k
    if not k:return (1,)
    w=WU(k-1)
    e=(0,0,160,100,80,60)[k] if k<=5 else 100
    X=conv((0,3*(1000+e),3*(1000+e),1000+e),w)
    Y=conv((0,3000-e,4000,1000+e),w)
    L=conv((0,3000,4000,1000),w)
    W=[]
    surplus=0
    for j in range(len(X)):
        c=min(X[j],Y[j]+surplus,L[j])
        W.append(c)
        surplus=X[j]-c
    assert W[-1]==1000**k
    return tuple(W)
def mixed(k,j):
 if k:
  for b in ((333,0)if j else(0,)):
   u=VS(j,b) if b else coeff(0,j)
   yield conv(WU(k),u)
 for a in ((75,54,95,0)if k else (0,)):
  for s in ((333,0)if j else (0,)):
   u=W(k,a) if a else coeff(k,0)
   v=VS(j,s) if s else coeff(0,j)
   yield conv(u,v)
def enough(n,d,k,E,t):
 if t<0:return True
 f=n-3*k-sum(size(e) for e in E)
 if f<0 or d<0 or d>n:return False
 j=E.count(SPOOL)
 p=conv(extraw(tuple(e for e in E if e!=SPOOL)),binom(f))
 return any(coefficient(w,p,d)>w[-1]*p[-1]<<t for w in mixed(k,j))
# Normalize a set of arbitrary retained marks, possibly disconnected.
@lru_cache(maxsize=48000)
def normalize(e):
 e=frozenset(x for x in e if not any(x!=y and (x&y)==y for y in e))
 if 0 in e:return None
 s=sum(x.bit_count()==1 for x in e)
 r=set(x for x in e if x.bit_count()>1)
 p=k=0
 E=[]
 while r:
  x=r.pop()
  y={x}
  while True:
   z={a for a in r if a&x}
   if not z:break
   r-=z;y.update(z)
   for v in z:x|=v
  mask=[i for i in range(x.bit_length())if x>>i&1]
  if len(y)==1 and len(mask)==2:p+=1
  elif len(y)==1 and len(mask)==3:k+=1
  else:
   T=tuple(sorted(sum(1<<j for j,b in enumerate(mask)if (v>>b)&1)for v in y))
   E.append(isom(T))
 return (s,p,k,tuple(sorted(E)))
@lru_cache(maxsize=25000)
def isom(e):
 # A simple valid relabeling heuristic using degrees then repeated refinement.
 x=size(e); bv=tuple(1<<j for j in range(x))
 color=(0,)*x
 for j in range(x):
  hv={r:tuple(sorted(color[l]for l,b in enumerate(bv)if b&r))for r in e}
  s=tuple((color[i],tuple(sorted(hv[r] for r in e if r&b))) for i,b in enumerate(bv))
  dic={k:i for i,k in enumerate(sorted(set(s)))}
  new=tuple(dic[k]for k in s)
  if color==new:break
  color=new
 o=sorted(bv,key=lambda b:color[b.bit_length()-1])
 u=tuple(sorted(sum(1<<i for i,b in enumerate(o)if b&r)for r in e))
 if len(e)==4 and x==6 and tuple(sorted(t.bit_count()for t in e))==(2,2,2,3):
  r=[t for t in e if t.bit_count()==2];v=next(t for t in e if t.bit_count()==3)
  if sum(r)==(1<<6)-1 and all((a&v).bit_count()==1 for a in r):return SPOOL
 return u
@lru_cache(maxsize=10000)
def initials(e):
    C={}
    for i in range(size(e)):
        u=1<<i
        r=tuple(x for x in e if x&u)
        C[r]=C.get(r,0)|u
    return tuple(C.values())
@lru_cache(maxsize=35000)
def part(e,q):
    k=normalize(tuple(x&~q for x in e))
    if k is None:return None
    s,i,h,F=k
    f=size(e)-q.bit_count()-s-2*i-3*h-sum(size(a) for a in F)
    p=conv(conv(coeff(h,0),poly(F)),conv(pairs(i),binom(f)))
    return k,(0,)*s+p
@lru_cache(maxsize=36000)
def qparts(e,outer,d,threshold):
    out={}
    qcells=initials(e)
    def visit(q,j):
        r=part(e,q)
        if r is None:return
        st,w=r
        if coefficient(w,outer,d)<threshold:return
        out.setdefault((q.bit_count(),st,w),[]).append(q)
        for i in range(j,len(qcells)):
            m=qcells[i]&~q
            if m:visit(q|(m&-m),i)
    visit(0,0)
    return tuple((a,b,c,tuple(D)) for (a,b,c),D in out.items())
@lru_cache(maxsize=15000)
def pinbad(e,b):
 return normalize(tuple(x for x in e if not x&b))
basis=set()
four=False
@lru_cache(maxsize=65000)
def bound(n,d,k,E,t):
    if four and n>=30 and d==8 and t<=23 and k==0 and len(E)==len(E[0])==1 and E[0][0].bit_count()>=4:
        return True
    # A separate exact lower bound may be used for disjoint positive pools.
    if n>d and k>=0 and all(len(e)==1 and e[0].bit_count()>=3 for e in E):
        a=k+len(E)
        if a<=d and any(m>=3*q+1 and d>=r and n-d>=m-r and a<=q+d-r and t<=h+d-r for m,r,q,h in basis):
            return True
    return ordinary_bound(n,d,k,E,t)
def ordinary_bound(n,d,k,E,t):
 if d<0 or d>n:return False
 if t<0:return raw(n,d,k,E)>0
 if t==0:return raw(n,d,k,E)>1
 return enough(n,d,k,E,t)
def refined(e0,r,n,d,k,E,t):
 e=list(E);e.remove(e0)
 s,i,h,F=r
 assert n>d
 return impossible(n-s-i,d-s-i,k+h,tuple(sorted(tuple(e)+F)),t-i)
@lru_cache(maxsize=28000)
def positive(E,X,a,b,y):
 # add one complete query as new constraint
 V=list(E);A=[]
 shift=0;m=0
 for e,t in X:
  V.remove(e)
  A.extend(w<<shift for w in e)
  m|=t<<shift
  shift+=size(e)
 for k in range(a+b):
  A.append(7<<shift)
  m|=(1 if k<a else 3)<<shift
  shift+=3
 if shift+y>18:return None
 A.append(m|(((1<<y)-1)<<shift))
 s,i,h,H=normalize(tuple(A))
 return (s,i,h,tuple(sorted(tuple(V)+H)))
@lru_cache(maxsize=21000)
def polyW(E,k,j):
 P=extraw(E)
 return tuple(conv(P,w)for w in mixed(k,j))
@lru_cache(maxsize=60000)
def witness(V,p,u,bad,t):
 j=V.count(SPOOL)
 x=tuple(v for v in V if v!=SPOOL)
 return any(coefficient(w,p,bad)>w[-1]<<t for w in polyW(x,u,j))
def ways(n,d,k,E,t):
 tot=raw(n,d,k,E)
 f=n-3*k-sum(size(e)for e in E)
 half=1<<(t-1)
 assert f>=0
 # When many K components are touched it often suffices to select a small
 # subset and apply the entire kernel again to the other components.
 if k:
  stopB=witness(E,conv((0,2,3,1),binom(f)),k-1,d,t-1)
  upper=k+1
  for j0 in range(2,min(k,6)+1):
   if witness(E,conv(polyadd(coeff(j0,0),pairs(j0),-1),binom(f)),k-j0,d,t-1):
    upper=j0
    break
 else:stopB=False; upper=1
 # First enumerate all ways to intersect the smaller non-isolated components.
 outer=conv(coeff(k,0),binom(f))
 for part in product(*(qparts(e,conv(outer,poly(E[:i]+E[i+1:])),d,tot-half) for i,e in enumerate(E))):
  z=sum(w[0]for w in part)
  s,i,h=(sum(w[1][j]for w in part)for j in range(3))
  r=tuple(sorted(u for w in part for u in w[1][3]))
  V=tuple(e for e,w in zip(E,part) if not w[0])
  H=tuple((e,w)for e,w in zip(E,part) if w[0])
  P=poly(tuple(e for e,w in H))
  Pv=(1,)
  for e,w in H:Pv=conv(Pv,w[2])
  base=conv(poly(V),Pv)
  for b in range(min(upper,1 if stopB else k+1)):
   for a in range(upper-b):
    v0=conv(base,conv(coeff(k-a-b,0),pairs(a)))
    if tot-coefficient(v0,binom(f),d-b)>half:break
    for y in range(f+1):
     if a+b+y+z==0:continue
     v=coefficient(v0,binom(f-y),d-b)
     if tot-v>half:break
     if v>half or v<=0 or v>=tot:continue
     # untouched components have their full weight at positive child
     out=conv(conv(coeff(a+b,0),P),binom(f))
     neg=(0,)*b+conv(conv(Pv,pairs(a)),binom(f-y))
     pos=polyadd(out,neg,-1)
     if witness(V,pos,k-a-b,d,t-1):continue
     nn=n-2*a-3*b-y-z-s-i
     dd=d-a-b-s-i

     # Every accepted case is a restriction of one branch with a smaller budget.
     if nn>dd and impossible(nn,dd,k-a-b+h,r,t-1-a-i):continue
     if y>=3 and impossible(n,d,k+1,E,t-1):continue
     if y>=4 and impossible(n,d,k,tuple(sorted(E+((15,),))),t-1):continue
     if a and y and impossible(n,d,k-1,tuple(sorted(E+(isom((7,9)),))),t-1):continue
     if (a+b or y) and impossible(n-1,d-1,k-int(y==0),E,t-1):continue
     def pin_every_representative(e,w):
      return all(any(refined(e,pinbad(e,1<<j),n-1,d-1,k,E,t-1)
                     for j in range(size(e)) if q>>j&1) for q in w[3])
     if any(pin_every_representative(e,w) for e,w in H):continue
     # If a size limit is exceeded this optional route is omitted.
     if y+z+a+2*b <= (5 if z else 6):
      for U in product(*(w[3] for e,w in H)):
       r0=positive(E,tuple((e,u)for (e,w),u in zip(H,U)),a,b,y)
       if r0 is None:break
       s1,i1,k1,V1=r0
       if not impossible(n-s1-i1,d-s1-i1,k-a-b+k1,V1,t-1-i1):break
      else:continue
     # Three further positive restrictions use any two sampled positions
     # within one triple, one position apiece from two triples, or one
     # position from a triple and two previously free positions.
     if b and impossible(n-1,d-1,k-1,E,t-2):continue
     if a>=2 and impossible(n,d,k-2,tuple(sorted(E+(isom((7,56,9)),))),t-1):continue
     if a and y>=2 and impossible(n,d,k-1,tuple(sorted(E+(isom((7,25)),))),t-1):continue
     if y>=5 and impossible(n,d,k,tuple(sorted(E+((31,),))),t-1):continue
     yield z,s,i,r,a,b,y
DPOOL=(17,34,68,136,304,704,768)
def d_alias(e):
    if len(e)==7 and size(e)==10:
        P=[x for x in e if x.bit_count()==2]
        R=[x for x in e if x.bit_count()==3]
        if len(P)==5 and len(R)==2 and not R[0]&R[1] and sum(P)==1023:
            if all((x&y).bit_count()<=1 for x in P for y in R) and all(x&(R[0]|R[1]) for x in P):
                assert all(not x&y for i,x in enumerate(P) for y in P[:i])
                return DPOOL
    return e
def alias(pt):
    n,d,k,E,t=pt
    return n,d,k,tuple(sorted(map(d_alias,E))),t

allowed=set()
checked=set()
stack=[]
def impossible(n,d,k,E,t):
    pt=n,d,k,E,t
    if stack:assert t<stack[-1]
    if pt in checked or bound(*pt):return True
    if pt not in allowed:return False
    assert t>0 and raw(n,d,k,E)>1
    stack.append(t)
    missed=next(ways(*pt),None)
    assert missed is None,(pt,missed)
    stack.pop()
    checked.add(pt)
    return True

certdir=Path(__file__).resolve().parent
def include(name):
    with (certdir/name).open() as fh:
        for line in fh:allowed.add(literal_eval(line))

def add_batch(points):
    # A batch is activated only after all of its lower bounds were checked.
    basis.update(points)
    bound.cache_clear()

def direct(n,d,h):
    include('direct%d.cert'%n)
    assert impossible(n,d,0,(),h)
    add_batch([(n,d,0,h)])
    print('Direct M(%d,%d) > %d.'%(n,d,h),flush=True)

def stage(exe,n,d,h,kmax):
    include('proof%d.cert'%n)
    terminals=set()
    for k in range(kmax+1):
        run=subprocess.run([exe,str(n),str(d),str(h-k),str(k)],stdout=subprocess.PIPE,text=True,check=True)
        for line in run.stdout.splitlines():
            nn,dd,tt,*F=map(int,line.split())
            s,i,u,E=normalize(tuple(sorted(F)))
            assert i==s==0
            terminals.add(alias((nn,dd,u,E,tt)))
    for p in sorted(terminals):assert impossible(*p),p
    add_batch((n,d,k,h-k)for k in range(kmax+1))
    print('M(%d,%d) > %d. K=0..%d. %d distinct terminals. %d checked nodes overall.'%(n,d,h,kmax,len(terminals),len(checked)),flush=True)

def init():
    checkfirst()
    for d in [6,7]:
        m=3*d+2
        rows=seed.verify(certdir/('seed%d.cert'%d),(m,d,3*d-1))
        D=set()
        for nn,dd,h,A in rows:
            if nn!=m or dd!=d:continue
            used=0
            for x in A:
                if x.bit_count()!=3 or x&used:break
                used|=x
            else:D.add((m,d,len(A),h))
        add_batch(D)
    direct(23,6,18)
    direct(26,7,21)

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Use bash run.sh')
    init()
    stage(sys.argv[1],27,8,23,4)
    direct(30,8,24)
    assert impossible(30,8,0,((15,),),23)
    four=True
    bound.cache_clear()
    print("Before M(33,8) checked states:",len(checked))
    direct(33,8,25)
    print("Overall checked states:",len(checked))
