"""Verify the 13-item separation by direct enumeration and bipartite matching."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

n, d = 13, 11
U = (1 << n) - 1

def edge(i, j):
    return (j < 12 and i // 4 != j // 4) or (j == 12 and i == 0)

positive = [(1 << i) | (1 << j) for i,j in combinations(range(n), 2) if not edge(i,j)]
V = {D for D in range(U + 1) if D.bit_count() <= d and all(D & q for q in positive)}
left = {D for D in V if D.bit_count() == d}
right = {D for D in V if D.bit_count() == d-1}
pendant = U ^ (1 | (1 << 12))
witness = right | {pendant}
assert (len(left), len(right)) == (49,64) and V == left | right
assert witness <= V and len(witness) == 65
assert all((D ^ E).bit_count() >= 2 for D,E in combinations(witness, 2))
assigned = {}
def augment(D, seen):
    for i in range(n):
        E = D ^ (1 << i)
        if E not in right or E in seen:
            continue
        seen.add(E)
        if E not in assigned or augment(assigned[E], seen):
            assigned[E] = D
            return True
    return False
for D in sorted(left):
    augment(D, set())
assert len(assigned) == len(set(assigned.values())) == 48
assert all((D ^ E).bit_count() == 1 for E,D in assigned.items())
assert len(V) - len(assigned) == len(witness)
print('PASS. Counts', len(left), len(right), 'matching', len(assigned), 'independent set', len(witness))
