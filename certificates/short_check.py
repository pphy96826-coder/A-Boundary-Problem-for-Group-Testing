"""Direct check of the 27-item counterexample. Standard library only."""
import gzip, itertools, struct
from pathlib import Path

raw = gzip.decompress(Path(__file__).with_name('tree27.bin.gz').read_bytes())
words = iter(struct.iter_unpack('<I', raw))

def visit(candidates, depth):
    q, = next(words)
    if not candidates or depth > 25 or q >= 2**27:
        raise ValueError("invalid node")
    if q == 0:
        if len(candidates) != 1:
            raise ValueError("ambiguous leaf")
        return depth
    no, yes = [], []
    for D in candidates:
        (yes if D & q else no).append(D)
    return max(visit(no, depth + 1), visit(yes, depth + 1))

bits = [1 << j for j in range(27)]
inputs = [sum(a) for a in itertools.combinations(bits, 9)]
height = visit(inputs, 0)
if next(words, None) is not None or len(inputs) != 4686825:
    raise ValueError("length or count mismatch")
print("PASS", len(inputs), "inputs, height", height)
