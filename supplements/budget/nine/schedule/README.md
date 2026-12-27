# Exact allowances for every set of suffix counts

**pphy96826-coder**

Consider adaptive noiseless OR testing with $d$ defectives among $n$
items and pools of size at most four. Record the answers to tests with
three or four items. Let $P$ count their positive answers. Fix any set
$S$ of nonnegative integers. Mark a negative answer in this record if
the number of positive answers **after it** belongs to $S$. Define

$$
R_S=2P+\mathbf 1\{\text{at least one marked answer}\},\qquad
a_S=18+\mathbf 1\{1\in S\}.
$$

Write $T_S(n,d,b)$ for the minimum height among correct trees satisfying
$R_S\le b$ on every feasible input. Let

$$
A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\},\qquad
H(n,d)=\min\{n-1,\lfloor(n+3d-1)/2\rfloor-1\}.
$$

## The exact threshold

Suppose $d\ge10$, $n\ge3d$ and $n-d$ is even, or let $(n,d)$ be one of
$(26,8),(27,9),(29,9)$. Then

$$
T_S(n,d,b)< A(n,d) \quad\Longleftrightarrow\quad b\ge a_S .
$$

For all $n>d\ge10$, $0\le b\le27$ and $b<2d$, the entire height
function on this band is

$$
T_S(n,d,b)=
\begin{cases}
A(n,d),& b<a_S,\\
H(n,d),& b\ge a_S.
\end{cases}
$$

The two heights coincide at odd good counts and below the diagonal.
The allowance of 18 therefore distinguishes the schedules precisely
in the range where the two heights differ.

## Proof

The [last-pair obstruction](../lastpair/) gives a path with at least
ten positive large tests or with $+^8-+$ as a subsequence. Hence some
path has $R_S\ge18$ for every schedule. If $1\in S$, the bound is 19.
Indeed, if the path has only nine positive large answers, the displayed
negative has exactly one positive large answer after it. This proves
the lower branch since singleton-and-pair testing achieves $A$.

For the upper branch, the supplied witness on $(26,8)$ has height 23.
Every path has at most ten large tests and at most nine positive large
answers. On **every** path with nine positives and one negative, the
negative is ninth. Thus the same tree satisfies $R_S\le a_S$ for all
$S$. In particular, when $1\notin S$ no negative on a path with
nine positives is marked.

Deleting a negative leaves the suffix counts of all remaining negatives
unchanged. Deleting a positive reduces $2P$ by two and can add at most
one to the mark indicator. The witness therefore lifts to $(27,9)$ at
height 25, with all allowances preserved. The [pair extension and
diagonal propagation](../samepath/#sharpness) give height $H$ whenever
$d\ge9$ or $n\ge d+18$. The same upper bound follows directly in Lean
from the witness for $S=\mathbb N_0\setminus\{1\}$. A path of score at
most 18 for that schedule has at most nine positives, so it has score
at most 19 under every schedule.

Finally $R_S\le b$ implies $P\le\lfloor b/2\rfloor$. For $b<2d$
and $b\le27$ the positive-count lower bound from the verified
fourteen-defective endpoint yields height at least $H$.
This proves the second formula. For the first formula no upper limit
on $b$ is needed because $H=A-1$ in its stated range.

## Verification

Run `sh run.sh` here with C++17, Python 3 and gzip. The optional first
argument supplies the directory containing the original `audit.cpp`
and `independent/forward.cpp`. The script instruments disposable copies
of both checkers. One recursively partitions the candidate families
and reads the record as a binary number. The other simulates each input
separately and counts the position of the final large negative. Both
check the following totals.

| Items | Defectives | Inputs | Height | Width | Inputs with $+^8-+$ | Other ten-answer words with nine positives |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 26 | 8 | 1,562,275 | 23 | 4 | 1,159 | 0 |
| 27 | 9 | 4,686,825 | 25 | 4 | 1,824 | 0 |

The witness was obtained by replacing subtrees of the earlier
width-four strategy. Its SHA-256 digests are
`31c7503c4035630d56b96578d77b12337ac6b16c64a25224c08d9b10b759bf95`
for `pure.tree.gz` and
`39240d323eea75a1aeb285e0a34f9efe7ce5178e44af5224f789e8815b09135a`
for the raw preorder.

The Lean module `Budget.ScheduleExact` imports a compressed certificate
for the upper bound. The kernel checks 58 new program blocks and
119 links, reusing existing proofs where a total charge bound suffices.
To regenerate the certificate from the repository root, run

```sh
cd lean
base=../supplements/budget/nine
python3 tools/generate_schedule.py "$base/strategy.tree.gz" \
  "$base/combined.tree.gz" "$base/schedule/pure.tree.gz"
lake build Budget.ScheduleExact
```

In namespace `HHW.Budget.FirstNegative`, `exceptional26`,
`exceptional27`, `schedule_upper` and `schedule_middle` are unconditional.
Theorems `schedule_exact` and `schedule_height` take the explicit
finite premise `LastEndpoint`. Its C++ search and independent replay
are described in the [last-pair proof](../lastpair/).
