"""Exhaustive OR decision tree check with the Python 3.10+ standard library."""
from array import array
from math import comb
from pathlib import Path
import gzip
import sys

def check(path, n, d, h, positive=()):
    data = Path(path).read_bytes()
    if data.startswith(b'\x1f\x8b'):
        data = gzip.decompress(data)
    words = array('I')
    if words.itemsize != 4:
        raise RuntimeError("Requires a 32-bit unsigned int")
    words.frombytes(data)
    if sys.byteorder != 'little':
        words.byteswap()
    bound = 1 << n
    hist = [0] * (h+1)
    pos = 0
    def visit(cases, depth):
        nonlocal pos
        if depth > h or not cases or pos >= len(words):
            raise ValueError(('bad node', pos, depth, len(cases)))
        pool = words[pos]
        pos += 1
        if pool == 0:
            if len(cases) != 1:
                raise ValueError(('ambiguous', pos-1, cases[:2]))
            hist[depth] += 1
            return
        if pool >= bound:
            raise ValueError(('invalid query', pos-1, pool))
        lo, hi = [], []
        for bad in cases:
            (hi if bad & pool else lo).append(bad)
        visit(lo, depth+1)
        visit(hi, depth+1)

    # Increasing enumeration of all d-subsets by the next larger bit pattern.
    sets = array('I')
    bad, total = (1 << d) - 1, 0
    while bad < bound:
        total += 1
        if not positive or all(bad & s for s in positive):
            sets.append(bad)
        bit = bad & -bad
        nxt = bad + bit
        bad = nxt | (((bad ^ nxt) >> 2) // bit)
    if total != comb(n,d):
        raise ValueError("enumeration failed")
    visit(sets, 0)
    if pos != len(words) or sum(hist) != len(sets):
        raise ValueError("wrong file length or incomplete cover")
    worst = max(j for j,x in enumerate(hist) if x)
    print('PASS',n,d,'tested',len(sets),'nodes',pos,'worst',worst)
    print('depth histogram', {j:x for j,x in enumerate(hist) if x})
    return hist

if __name__ == '__main__':
    if len(sys.argv)==1:
        check(Path(__file__).with_name('tree27.bin.gz'),27,9,25)
    else:
        f,n,d,h,*p = sys.argv[1:]
        check(f,int(n),int(d),int(h),tuple(map(int,p)))
