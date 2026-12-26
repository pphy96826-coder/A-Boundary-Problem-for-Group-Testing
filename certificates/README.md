# Standalone certificates

[中文说明](README.zh-CN.md) · [Paper](../paper/main.pdf) · [Lean project](../lean)

All commands below run in this directory. The notation is `M(n,d)` with the number of items first. Each test asks whether a pool contains any of the exactly `d` defectives. The maximum number of tests is taken over every possible defective set.

## Two independent checks

Use Python 3.10 or later, with its standard library.

```sh
python3 short_check.py
python3 audit_lower.py
```

The first script reads only the 27-item tree. It enumerates all 4,686,825 inputs, checks the pool masks, rejects empty branches and ambiguous leaves, and checks the depth bound and the end of the data. This suffices to refute the finite conjecture.

The second reads only `lower27.txt`. It derives the lower bounds 25 and 26 at (27,9) and (27,10) by checking 596 rows covering 869,029 vectors of query counts. The lower bounds allow every adaptive OR test. These results and the individual-testing upper bound imply the exact values. See the paper for the format of the signed witnesses and for the monotonicity argument giving the threshold.

## Tree format

After gzip decompression the tree is a preorder sequence of little-endian unsigned 32-bit integers. Zero is a leaf. For a positive word, bit 0 denotes item 1, bit 1 denotes item 2, and so on. The negative subtree comes first, followed by the positive one. The answer at a leaf is the unique input consistent with the path.

| File | Items | Defectives | Prior information | Height |
|---|---:|---:|---|---:|
| `tree27.bin.gz` | 27 | 9 | None | 25 |
| `tree26.bin.gz` | 26 | 8 | None | 23 |
| `K2.bin.gz` | 26 | 8 | Both {1,2,3} and {4,5,6} positive | 21 |
| `seed/seedD.bin.gz` | 18+D | D = 1,…,7 | None | 7+2D |

The SHA-256 of the **decompressed** 27-item tree is

```text
a071d80344b4c265846331d5cd55e90d042fe87a756184553f3bc9dd3d5f80b6
```

## Wider checks

```sh
python3 run_checks.py
bash run_cpp.sh
python3 verify_lower.py
bash generate/build.sh verify_boundary.cpp -o verify_boundary
./verify_boundary
bash generate/build.sh audit.cpp -o audit
./audit
```

- The first two commands check all ten trees. The C++ program parses each tree before routing individual inputs through it and tests for collisions and unvisited leaves.
- The third derives five lower bounds from scratch. The C++ boundary checker derives fourteen bounds, including the decisive lower bound at (23,7). Its optional audit compares the rejection procedure with unrestricted enumeration on small families.
- C++ commands require GCC or Clang with C++17 support, Bash and gzip. Keep assertions enabled. Set `CXX` to select the compiler.

## Walk a strategy

```sh
python3 play.py 9 16 17 18 19 20 21 22 23 25
python3 play.py 9 --manual
python3 play.py 40 --random 17
```

The first argument is the number of defectives. The default population is three times that number. Use `-n N` for a different population with at least 17 good items. The strategy in the simulator may ask a redundant test that is pruned in the full stored tree.

## Optional generation

`bash generate/rebuild.sh` searches for the seed strategies in a temporary directory and compares the decoded files byte for byte. Generation uses a little-endian machine and may break ties differently with a different standard library. Correctness of the supplied certificates can be checked without reproducing the search. Failure of a heuristic to find a tree establishes no lower bound.
