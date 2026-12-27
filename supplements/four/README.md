# Two defectives and four large tests give an eventual period of 5,484

**pphy96826-coder** · [Paper](four.pdf) · [LaTeX](four.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

Exactly two of $n$ items are defective. An adaptive noiseless OR test costs one. Each feasible path may use at most four tests of size at least three, counting either outcome. Let $M_4(n,2)$ be the minimum worst-case cost.

For **all sufficiently large** $n$,

$$
M_4(n,2)=\left\lceil\frac{72n+1976}{457}\right\rceil+\varepsilon(n),
\qquad M_4(n+5484,2)=M_4(n,2)+864.
$$

The correction $\varepsilon(n)$ is one on exactly 276 residue classes modulo 5,484 and zero on the others. Theorem 1.1 and `direct(n)` in [check.py](check.py) specify the correction. The shift 5,484 is the least positive shift giving an eventually constant height increment.

**No starting population is given.** The numerical representatives in the paper and script illustrate residues. The formula alone cannot certify the height at a particular finite population.

## Verification

Run `python3 -B check.py` here with Python 3.9 or later. The standard-library script checks 1,120 comparisons for the three-center conditions and 10,968 height comparisons over one period. It also checks the correction count, period and sharp ceiling constants.

The decision-tree arguments are proved in the paper. The arithmetic check does not establish an onset or certify optimal testing trees. The [three-large-test formula](../extra/extra.pdf) used in the proof has a [Lean verification](../../lean/Budget/ExtraFew.lean). The four-large-test theorem has no Lean certificate.
