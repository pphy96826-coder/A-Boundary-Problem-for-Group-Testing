"""Check all certificates, including the eight base cases for the induction."""
from pathlib import Path
from hashlib import sha256
from gzip import decompress
from math import comb
import verify

HERE = Path(__file__).resolve().parent
def tasks():
    for d in range(1, 8):
        yield f'seed/seed{d}.bin.gz', 18+d, d, 7+2*d, ()
    yield 'K2.bin.gz', 26, 8, 21, (7, 56)
    yield 'tree26.bin.gz', 26, 8, 23, ()
    yield 'tree27.bin.gz', 27, 9, 25, ()

if __name__ == '__main__':
    for name,n,d,h,p in tasks():
        path = HERE / name
        data = decompress(path.read_bytes())
        print(name, 'raw sha256', sha256(data).hexdigest(), flush=True)
        expected = comb(n,d) if not p else comb(n,d)-2*comb(n-3,d)+comb(n-6,d)
        if len(data) != (2*expected-1)*4:
            raise ValueError('file length')
        del data
        hist = verify.check(path, n, d, h, p)
        if sum(hist) != expected:
            raise ValueError('incomplete cover')
    print('All checks passed.')
