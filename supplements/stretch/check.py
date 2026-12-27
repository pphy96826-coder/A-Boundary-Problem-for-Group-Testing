"""Unrestricted adaptive OR tests. Reuse the eight-defective verifier and seeds."""

from ast import literal_eval
from functools import lru_cache
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions are required")

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "odd" / "second"
sys.path.insert(0, str(SHARED))
import verify as v
sys.path.pop(0)
assert Path(v.__file__).resolve() == (SHARED / "verify.py").resolve()

DIAMOND = (5, 10, 19, 28)
late = False
fresh = set()
# Number of states emitted per k, then the size of the normalized union.
EXPECTED = {
    27: ([30, 30, 28, 21, 1], 30),
    30: ([91, 91, 88, 69, 35, 1], 91),
    33: ([244, 244, 238, 200, 128, 43, 1], 244),
    36: ([694, 694, 688, 612, 403, 203, 1], 694),
}


@lru_cache(maxsize=65000)
def bound(n, d, k, E, t):
    """Keep the common bound and add one explicitly proved restriction."""
    assert n > d
    if late and d >= 4 and t >= 3 and DIAMOND in E:
        rest = list(E)
        rest.remove(DIAMOND)
        if bound(n - 3, d - 3, k, tuple(rest), t - 3):
            return True
    if (v.four and n >= 30 and d == 8 and t <= 23 and k == 0
            and len(E) == 1 and len(E[0]) == 1 and E[0][0].bit_count() >= 4):
        return True
    if k >= 0 and all(len(e) == 1 and e[0].bit_count() >= 3 for e in E):
        a = k + len(E)
        if a <= d and any(m >= 3*q + 1 and d >= r and n-d >= m-r
                          and a <= q+d-r and t <= h+d-r for m, r, q, h in v.basis):
            return True
    return v.ordinary_bound(n, d, k, E, t)


def include(name):
    with (HERE / name).open(encoding="ascii") as stream:
        for line in stream:
            pt = literal_eval(line)
            assert pt not in v.allowed, "Repeated expansion hint"
            fresh.add(pt)
            v.allowed.add(pt)


def stage(exe, n, d, h, kmax):
    if n == 27:
        v.include("proof27.cert")
    else:
        include(f"proof{n}.cert")
    terminals = set()
    counts = []
    for k in range(kmax + 1):
        args = [exe, str(n), str(d), str(h - k), str(k)]
        if n == 36:
            args.append(str(HERE / "early.cert"))
        run = subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True)
        lines = run.stdout.splitlines()
        counts.append(len(lines))
        for line in lines:
            nn, dd, tt, *F = map(int, line.split())
            assert 0 <= dd < nn <= n and all(0 < x < 1 << nn for x in F)
            s, i, u, E = v.normalize(tuple(sorted(F)))
            assert s == i == 0
            terminals.add(v.alias((nn, dd, u, E, tt)))
    assert (counts, len(terminals)) == EXPECTED[n], (n, counts, len(terminals))
    for p in sorted(terminals):
        assert v.impossible(*p), p
    v.add_batch((n, d, k, h - k) for k in range(kmax + 1))
    print(f"T({n},{d},k) > {h}-k for 0 <= k <= {kmax}. "
          f"Emitted {counts}, distinct {len(terminals)}, expanded {len(v.checked)}.", flush=True)


def triples(name, roots):
    include(name)
    batch = [(3*d, d, k, 3*d-2-k) for d, k in roots]
    for n, d, k, t in batch:
        assert v.impossible(n, d, k, (), t)
        print(f"T({n},{d},{k}) > {t}.", flush=True)
    v.add_batch(batch)


def main(exe):
    global late
    # The common checker invokes this hook both at roots and inside ways().
    v.bound = bound
    v.init()
    stage(exe, 27, 8, 23, 4)
    stage(exe, 30, 9, 26, 5)
    stage(exe, 33, 10, 29, 6)
    v.direct(30, 8, 24)
    assert v.impossible(30, 8, 0, ((15,),), 23)
    v.four = True
    bound.cache_clear()
    v.direct(33, 8, 25)
    triples("triple.cert", [(9, 4), (9, 5), (9, 6), (9, 7), (10, 5), (10, 6), (10, 7), (11, 7)])
    triples("k11.cert", [(11, 6)])
    late = True
    bound.cache_clear()
    stage(exe, 36, 11, 32, 6)
    triples("k12.cert", [(12, 7), (12, 8)])
    assert len(fresh) == 45639 and fresh <= v.checked, "Unused or missing hint"
    assert len(v.checked) == 49498, "Unexpected number of expanded states"
    print(f"Verified {len(v.checked)} expanded states and all 36 endpoints.", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Run bash run.sh")
    main(sys.argv[1])
