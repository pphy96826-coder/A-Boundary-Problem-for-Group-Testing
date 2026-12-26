"""Complete the two-positive-triples decision tree to full 26,8 and 27,9 cases."""
from array import array
import gzip, sys
from pathlib import Path

def read(name):
    data = Path(name).read_bytes()
    if data[:2] == b'\x1f\x8b':
        data = gzip.decompress(data)
    ans = array('I')
    ans.frombytes(data)
    if sys.byteorder != 'little':
        ans.byteswap()
    return ans

def write(name, data):
    out = data
    if sys.byteorder != 'little':
        out = data[:]
        out.byteswap()
    with open(name,'wb') as f:
        with gzip.GzipFile(filename='', fileobj=f, mode='wb', compresslevel=6, mtime=0) as z:
            z.write(out.tobytes())
    print(name,len(data),Path(name).stat().st_size,flush=True)

# The zero word is a leaf, otherwise emit the mask, the negative tree and the positive tree.
def singles(out, u, d):
    if d == 0 or d == u.bit_count():
        out.append(0)
        return
    x = u & -u
    out.append(x)
    singles(out,u-x,d)
    singles(out,u-x,d-1)

def items(u):
    while u:
        x = u & -u
        yield x
        u -= x

def small(out, cases, h):
    if len(cases)==1:
        out.append(0)
        return
    if h<1 or not cases:
        raise ValueError('small case')
    u = 0
    for c in cases: u |= c
    q = u
    opts = []
    while q:
        j=sum(1 for x in cases if x & q)
        if 0 < j < len(cases) and max(j,len(cases)-j)<=1<<(h-1):
            opts.append((abs(len(cases)-2*j),q.bit_count(),q))
        q=(q-1)&u
    for _,_,q in sorted(opts):
        ptr=len(out)
        out.append(q)
        try:
            small(out,[c for c in cases if not c&q],h-1)
            small(out,[c for c in cases if c&q],h-1)
            return
        except ValueError:
            del out[ptr:]
    raise ValueError((h,cases))

def one_triple(out, u, d, h):
    # The low three bits form the known positive triple.
    n=u.bit_count()
    if n-1<=h:
        # Trim redundant nodes of an individual testing tree when writing it.
        def rec(r,d,met):
            if met:
                singles(out,r,d)
                return
            if not r&7 or d<1:
                raise ValueError('invalid')
            x=r&-r
            if d==r.bit_count():
                out.append(0)
            elif not (r-x)&7:
                singles(out,r-x,d-1)
            else:
                out.append(x)
                rec(r-x,d,False)
                rec(r-x,d-1,True)
        rec(u,d,False)
    elif d==1:
        small(out,[1,2,4],h)
    elif d==2 and n<=7:
        small(out,[x|y for x in items(u) for y in items(u) if x<y and (x|y)&7],h)
    else:
        x,y,*_=items(u-7)
        out.append(x|y)
        one_triple(out,u-x-y,d,h-1)
        out.append(x)
        # x good and y bad, so delete both. If x bad, y remains unknown.
        one_triple(out,u-x-y,d-1,h-2)
        one_triple(out,u-x,d-1,h-2)

def build26(k):
    out=array('I',[7])
    singles(out,(1<<26)-1-7,8)
    out.append(56)
    one_triple(out,(1<<26)-1-56,8,21)
    print('26 prefix',len(out),flush=True)
    out.extend(k)
    return out
def append_pruned(out, tree, n, d, good):
    index = 0
    def walk(cases):
        nonlocal index
        q = tree[index]
        index += 1
        if q == 0:
            if len(cases)>1:
                raise ValueError('ambiguous')
            if cases:
                out.append(0)
            return
        no,yes=[],[]
        for c in cases:
            (yes if c&q else no).append(c)
        if no and yes:
            out.append(q & ~good)
        walk(no)
        walk(yes)
    def combinations(mask,d):
        if not d:
            yield 0
            return
        while mask.bit_count()>=d:
            x=mask&-mask
            mask-=x
            for a in combinations(mask,d-1):
                yield x|a
    walk(array('I', combinations(((1<<n)-1)&~good,d)))
    if index != len(tree):
        raise ValueError('tree length')

def build27(tree26):
    x=1<<26
    y=1<<25
    out=array('I',[x|y])
    singles(out,y-1,9)
    out.append(x)
    append_pruned(out,tree26,26,8,y)
    out.extend(tree26)
    return out

if __name__=='__main__':
    k=read(sys.argv[1])
    if len(k)!=2*707617-1:
        raise ValueError('K2 size')
    write('K2.bin.gz',k)
    a=build26(k)
    write('tree26.bin.gz',a)
    b=build27(a)
    write('tree27.bin.gz',b)
