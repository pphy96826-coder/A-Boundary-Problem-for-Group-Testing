# Order of the final two large answers

**pphy96826-coder**

Use the noiseless adaptive OR model of the [common-path proof](../samepath/).
Pools have size at most four. Write $P$ for the number of positive
large tests, with sizes three and four counted as large. Record only
the answers on large tests, in chronological order, as a word in
$+$ and $-$.

**Theorem.** Suppose $n>d\ge 10$, or $(n,d)$ is one of
$(26,8),(27,9),(29,9)$. Consider a correct tree of height less than

$$
A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}.
$$

Some feasible input gives at least ten positive large answers or
contains the subsequence $+^8-+$. In particular, if every path has
at most nine positive large answers and at most ten large tests,
**one input has precisely the word $+^8-+$**. This orders the answers
on that input. Other inputs may have the negative in a different
position. The two simultaneous caps are attainable in the
[parity range](../samepath/#sharpness).

## A charge determined by the suffix

For a set $S$ of nonnegative integers, mark a negative large answer
when the number of later positive large answers belongs to $S$.
Let $R_S$ be twice $P$ plus one if the word has any marked answer.
The full set gives the earlier ordered score. Here we use $S=\{1\}$.
The obstruction is $R_{\{1\}}\ge 19$ on some feasible input. If
$P\le 9$, that input has exactly nine positive large answers with one
negative after eight of them and before the last.

An integer allowance $a=2b+1-c$ uses $c\in\{0,1\}$. A positive large
test spends two. A negative large test spends one if $c=1$ and
$b\in S$, and spends nothing otherwise. Indeed the negative creates
an extra mark only if the suffix has exactly the indicated number of
positives. For an odd allowance the mark never affects admissibility.
For allowance $2b$ it matters only if the suffix already contains
$b$ positives. For $S=\{1\}$ the only charged negative transition
is $2\to 1$, or $(1,1)\to(0,0)$.

These transitions are nondecreasing functions of the starting allowance.
Deleting a negative cannot introduce a mark. Deleting a positive may
introduce a mark but decreases $2P$ by two. Thus restriction, removal
of deterministic queries and compression of an isolated positive pair
preserve the allowance bound. A splitting large test needs at least
two units. Every word of length at most $h$ has score at most $2h$,
so the cap $b\gets\min(b,h)$ is sound.

The [common-path recurrence](../samepath/) now uses the changed
negative transition. The ordinary bound for a large first test with
$b>0$ becomes

$$
\max\{1+L(n-4,d,b',c'),\;2+L(n-1,d-1,b-1,c)\},
$$

where $(b',c')=(0,0)$ when $(b,c)=(1,1)$ and $(b',c')=(b,c)$
otherwise. All other terms in that recurrence are unchanged.
Prepending a large positive leaves the flag fixed, and changing the
flag at fixed $b$ alters an allowance by just one unit. Thus the same
induction on the number of defectives and the population applies.

The finite checks rule out allowance 18 at heights 23 and 26 on
$(26,8)$ and $(29,9)$ respectively. The second endpoint alone suffices
for the general propagation. The first strengthens the ordinary lower
bounds used to certify the second. Because every $S$ containing one
has $R_S\ge R_{\{1\}}$, the obstruction holds for all those schedules.
Where the simultaneous caps are attainable at height $A-1$, the least
such allowance is exactly 19.

## Reproduction

Run `sh run.sh` here. The script uses Python 3, gzip and C++17.
An optional argument supplies the directory containing `samepath/`,
`independent/` and `combined.tree.gz`. The short source transformation
in `derive.py` changes the negative transition in disposable copies of
both proof programs. It also adds a position counter to the independent
forward simulator. The replay reconstructs each needed family and
checks all query orbits.

| Phase | Search entries | Verified records | Terminal checks |
| --- | ---: | ---: | ---: |
| Unrestricted boundary | 69,794 | 56,055 | 0 |
| Width four at $(26,8)$ | 339,814 | 189,625 | 101,352 |
| Width four at $(29,9)$ | 1,347,019 | 539,767 | 132,522 |

Among the inputs of the supplied witness with exactly ten large tests
and nine positive large answers, the only negative has the following
positions. Positions start at one.

| Instance | Seventh | Eighth | Ninth | Other positions |
| --- | ---: | ---: | ---: | ---: |
| $(26,8)$ | 24 | 268 | 1,106 | 0 |
| $(27,9)$ | 24 | 387 | 1,748 | 0 |

The Lean module `Budget.LastPair` gives the finite condition as
`LastEndpoint`. In namespace `HHW.Budget.FirstNegative`,
`ten_or_pattern` proves the dichotomy, `last_pair` the exact word under
the simultaneous caps and `last_exact` the sharp allowance. The finite
search and independent replay are external to Lean.
