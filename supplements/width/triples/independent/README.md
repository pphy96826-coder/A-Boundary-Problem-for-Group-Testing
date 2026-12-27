# Forward audit of the width-three strategy

**pphy96826-coder**

Run `sh run.sh` here with the supplied `../strategy.tree.gz`, or pass
the path of that archive as the script's first argument. The script uses
C++17, gzip and either sha256sum or shasum. It checks the compressed and
raw SHA-256 digests, runs the simulator and compares its output with all
entries in `expected.txt`.

The simulator visits each fixed-weight input separately in increasing
integer order. Reading the preorder backwards with a stack supplies the
positive-child offsets. On 29 items every input must reach a distinct
leaf. There are exactly as many leaves as inputs. The all-positive
opening has six disjoint triples.

On 30 items the first query tests items 16 and 30, numbered from one.

- A negative answer leaves 28 items. Test singletons until all ten
  defectives or all eighteen remaining good items have been found.
- After a positive answer, test item 30. If it is defective, run the
  original tree on the other 29 items.
- If item 30 is good, item 16 is defective. Suppress item 16 in every
  subsequent query. The remaining input has weight nine and is a
  29-item input with bit 16 set to zero. During the 29-item run the
  simulator records the outcomes seen at each node on precisely this
  subset. It drops each test having just one possible outcome.

The two positive cases have distinct initial transcripts. Within
each case the leaf map is checked for injectivity. The singleton case
uses a full binary tree with one fewer test node than leaves. Counting
its nodes, the initial pair, the singleton test of item 30 and both
copies of the 29-item tree gives the full node profile.

| Items | Defectives | Inputs | Height | Width | Maximum triples | Maximum positive triples |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 29 | 9 | 10,015,005 | 26 | 3 | 20 | 16 |
| 30 | 10 | 30,045,015 | 28 | 3 | 20 | 16 |

The profile records both maxima of the supplied strategy. This audit
checks feasibility and makes no claim that their values are minimal.
