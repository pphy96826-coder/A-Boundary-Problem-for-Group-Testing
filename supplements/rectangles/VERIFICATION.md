# Independent triples, construction and verification

**pphy96826-coder** · [Result](README.md) · [中文](README.zh-CN.md) · [Paper](rectangles.pdf)

## Reproduction

Run the following with Python 3.10 or newer, using only its standard library.

```sh
python3 lower.py
python3 upper.py
```

The lower check uses no data file. The upper check reads the 511 hexadecimal integers in `pools.txt`, beside the script. Expected output is

```text
All lower bounds through eighteen verified.
198 nontrivial failures; 524 splits
Verified 23 tests of size at most three on all 4782969 inputs.
Three-positive branch: 846369 inputs, 512 terminal families, 65701 rows before binary replication.
```

## Upper bound

Write $x_0,\ldots,x_{13}$ for the symbols. Item $(i,a)$ is defective when $x_i=a$. A single triple costs two tests. Three triples cost five tests using only singles and pairs. For the latter, ask $x_0=0$ or $x_1=0$. A negative leaves two binary choices and a triple. On a positive, ask $x_0=1$ or $x_2=0$. A negative leaves a binary choice for $x_2$ and four possibilities for $(x_0,x_1)$, solvable by asking $x_1=0$ and then a singleton. On a positive test $x_0=1$ alone. If true then $x_1=0$ and $x_2$ is unrestricted. Otherwise $x_2=0$ and the same four possibilities remain. This proves the upper bound for $r\le13$ by grouping triples in packets of three.

For fourteen triples, use the following three tests, continuing down this list only on positive answers.

1. $x_0=0$ or $x_1=0$.
2. $x_2=0$ or $x_3=0$.
3. $x_0=1$ or $x_2=1$ or $x_4=0$.

A first negative leaves two binary choices and twelve triples, for a total of $1+2+4\cdot5=23$ tests. A second negative leaves two binary choices, a five-point factor on $(x_0,x_1)$ and ten triples. Use the positive continuation of the five-test construction on the five-point factor with a fresh triple. This costs $2+2+4+3\cdot5=23$ in total. A third negative gives two four-point factors, one binary choice and nine triples. The factor on $(x_0,x_1)$ permits $(0,0),(0,1),(0,2),(2,0)$, which take two tests by asking $x_1=0$ and then one singleton. The other factor is identical. The total is $3+2\cdot2+1+3\cdot5=23$.

### The three-positive branch

Exactly 43 possibilities for the first five symbols remain. The other nine are free. The following construction uses twenty more tests. At a node let $X$ be the possible assignments of the earlier symbols, and let $x_i$ be the next free symbol, starting at $i=5$. An earlier coordinate already decoded by a separate singleton may be omitted from all rows. At this node the prescribed pool consists of at most two old items and the new item $(i,2)$. Write $A\subseteq X$ for the rows that avoid the old items.

* On a negative, keep $A$. The new symbol has values 0 or 1. Resolve it by a singleton, then omit it. The node has used two tests.
* On a positive, keep precisely $(X\times\{2\})\cup((X\setminus A)\times\{0,1\})$. The node has used one test.

If $|X|=n$ and $|A|=a$, the resulting row counts are $a$ and $3n-2a$. A useful way to find suitable tests is to try values of $a$ near $3n/4$. In the first node, the old items are $(1,1),(3,1)$ and the split gives 30 and 69 rows. Each successor has eight free symbols. Nine iterations account for all remaining coordinates.

In the supplied data the first node has index $1$. Children have indices $2j$ on a negative and $2j+1$ on a positive. Line $j$ encodes the old items of node $j$ in hexadecimal, with bit $3i+a$ representing item $(i,a)$. The new item is implicit. No prescribed test touches a coordinate omitted earlier. Thus every omitted binary choice can use two identical continuations. The checker verifies these facts directly.

There are 512 terminal families after nine iterations. The checker constructs an OR decision tree for every such family in the remaining height. It tries pools of one, two or three items whose two outcomes differ in size by at most one and recursively checks both children. Equal incidence columns can be identified since one representative item realizes each column. Complementary cuts need to be checked only once. Failure to find such a tree would reject the data. All families pass. The total number of checked rows before replication of omitted binary coordinates is 65,701. Restoring those coordinates accounts for $43\cdot3^9=846,369$ inputs. The other three exits are direct products of the small families described above, checked with their stated budgets.

## Lower bound through eighteen triples

At a node keep a product of independent factors. Usually a factor is a single symbol of size $j$ permitting all unary predicates. If one has arisen by merging several symbols, allowing every predicate on the merged symbol only makes the problem easier. One exception of 43 assignments will be described below.

A binary factor may always be charged one test and removed. Simulate every query until the first that depends on this symbol. Choose its value outside the unary subset in that query. This makes the answer nonmembership regardless of all other symbols, so simulate that response at no cost and carry the fixed value thereafter. Every path must reach such a query since the symbol is independent. Unrelated queries and all later queries still test rectangles on the surviving factors. Conversely the symbol can be tested once by itself.

Suppose the factors have sizes $j_1,\ldots,j_s$, the height is $h>0$, and $N=\prod j_i$. Necessarily $N\le2^h$. For a first nonconstant query let $m_i$ be the number of choices of factor $i$ retained by its rectangle. The membership branch has $\prod m_i$ inputs and therefore
$$
             1\le m_i\le j_i,\qquad
             N-2^{h-1}\le \prod m_i\le2^{h-1}.
$$
Permuting identical factors is harmless. Every factor with $m_i=j_i$ is retained unchanged on either branch. Write $I=\{i:m_i<j_i\}$. On membership, replace the touched factors with ordinary symbols of sizes $m_i$ for $i\in I$. On nonmembership merge the touched factors to a symbol of size
$$
                  \prod_{i\in I}j_i-\prod_{i\in I}m_i.
$$
Both changes only relax future queries. Sizes one can be discarded. The same reasoning applies after an arbitrary sequence of answers.

When the touched factors have sizes $5,5,3$ and retain $4,4,2$ respectively, use a more precise factor on nonmembership. Up to relabeling it has the $43$ choices
$$
 \{(x,y,z)\in\{0,\ldots,4\}^2\times\{0,1,2\}: x=0\ \text{or}\ y=0\ \text{or}\ z=0\}.
$$
Future queries on this factor are still intersections with rectangles. Until it is next touched, record its type separately as $-43$. On the first subsequent query touching it, the number of retained choices must be the size of an intersection with a Cartesian rectangle. Compute this set of sizes by enumerating $32\cdot32\cdot8$ rectangles on this small grid. In particular 31, 32 and 33 are all absent. After it is touched the usual relaxation of the successors applies.

### Reading the optional table

Run `python3 lower.py` with Python 3.10 or newer. The optional argument `--table` lists the failed states and, for each possible first split, one successor that fails. A row includes the parent tuple and height, followed by the touched $(j_i,m_i)$ pairs and the chosen successor tuple and height after stripping binary symbols. The positive sign of a displayed 43 in the touched list simply records its cardinality. Its structural type is visible in the parent tuple.

The function `possible` returns false only if the counting bound fails or every possible first split has a child already proved impossible. The early true return is a relaxation and makes no mathematical assertion about solvability. Each recursive call lowers the height, so induction proves the implication of every false return. The check rejects all eighteen target heights $\lceil23r/14\rceil-1$, with $198$ nontrivial rejected states and $524$ splits. The first thirteen targets account for the $39$ states and $72$ splits shown in the paper. No unrestricted group-testing certificates or other programs enter this proof.

At fourteen the leaf count suffices. At fifteen, height 24 requires retaining two values in each of two ternary factors, with all other factors untouched. The membership branch then leaves thirteen triples at height 21 after removing the two binary factors. At sixteen, height 26 allows five initial retention patterns, namely $(1)$, $(2)$, $(1,2)$, $(2,2)$ and $(2,2,2)$. The first two leave fifteen triples at height 24 on the branch with a binary factor. The other three require rejecting products with one merged factor of size 7, 5 or 19, respectively, at height 25. These are the main additional computations. At seventeen, height 27 admits no first split. At eighteen, height 29 permits only $(1)$, $(2)$ and $(2,2)$, each reducing on one branch to seventeen or sixteen triples at the already excluded height.
