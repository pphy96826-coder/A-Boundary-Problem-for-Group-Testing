# Independent replay of the width-four result at (29,9)

**pphy96826-coder**

Run `sh run.sh` with a C++17 compiler, Python 3 and standard shell
utilities. The script finds `check_budget.cpp` and
[`check_diagonal.cpp`](../check_diagonal.cpp) in the distributed
directory hierarchy. Two optional arguments supply their respective
directories explicitly. All intermediate files reside in a temporary
directory and no network access is needed.

The verifier reconstructs three sets of lower bounds in order.

1. It excludes height $3d-2$ at $(3d,d)$ for $1\le d\le8$ without
   a width restriction.
2. It excludes height 23 at $(26,8)$ with width at most four and
   at most nine tests of size at least three on any path.
3. Under those same two restrictions it excludes height 26 at
   $(29,9)$.

Each phase starts with an empty proof cache. The temporary copy of the
earlier search omits its independent positive-only phase. Both answers
to a large test count in the width-four phases. The printed branch
suggestions record a phase identifier, $n,d,h,b$, and three
length-prefixed mask lists giving the current clauses and the
suggested positive and negative obstructions. No precomputed rejection
status or count is accepted.

For each reachable record, `replay.cpp` verifies every signed child
reference and checks coverage of all first-test orbits. It uses
the reductions in the parent guide, explicitly trying each
uncompressed pool when computing the disjoint-pool bound. At short
terminal states it checks all attainable unions of up to four item
columns on at most 64 compatible inputs. This recurrence has no
search-effort limit.

The third phase starts from the width-four bound at $(26,8)$. For a
budget $b\le9$ the ordinary first-test inequality gives

$$
T_b(27,9)\ge\min\{26,2+T_b(26,8)\}=26.
$$

The one-item inequalities therefore imply
$T_b(n,9)\ge\min(n-1,26)$. The earlier basic bounds for $b<d$ extend
to $d=9$ by the same induction. At $d=8$ and $n\ge26$ the stronger
lower bound 24 is used only for $b\le9$. A spare budget column is
needed to prepend one known positive pool. At $d=9,b=10$ the verifier
starts with binary leaf capacity and the ordinary first-test recurrence.
It never assumes the failed unrestricted boundary claim at $(27,9)$.

This is a finite computer-assisted check outside the Lean kernel.

| Phase | Verified hints | Recursive calls | Direct terminal recurrences |
| --- | ---: | ---: | ---: |
| Unrestricted boundary | 56,055 | 418,532 | 0 |
| Width four at $(26,8)$ | 170,390 | 1,828,613 | 90,968 |
| Width four at $(29,9)$ | 220,711 | 2,188,695 | 40,685 |
