# Fourteen independent triples give the first saving over pair tests

**pphy96826-coder** · [Paper](rectangles.pdf) · [LaTeX](rectangles.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

There are $r$ disjoint triples, **each containing exactly one defective**. An adaptive test reports whether a chosen pool contains a defective. In terms of $r$ ternary symbols, a negative answer means that their joint value lies in a Cartesian rectangle.

Let $L_q(r)$ be the optimal worst-case cost with at most $q$ items per test and $L_\infty(r)$ the unrestricted cost. Then

$$
L_\infty(r)=L_3(r)=\lceil23r/14\rceil\qquad(0\le r\le18).
$$

The [singleton-and-pair result](../terminal/terminal.pdf) gives $L_2(r)=\lceil5r/3\rceil$ for every $r$. At fourteen triples, tests of up to three items achieve 23 tests, saving one over the pair limit of 24. For any $r$, using blocks of fourteen gives $L_3(r)\le\lceil23r/14\rceil$. These results require the per-triple promise. Knowing only the total count $d=r$ among $3r$ items gives a different problem.

## Verification

Run both scripts here with Python 3.10 or later. They use only the standard library.

```sh
python3 -B lower.py
python3 -B upper.py
```

[lower.py](lower.py) verifies 198 nontrivial rejected states and 524 splits through eighteen triples. [upper.py](upper.py) reads the 511 entries in [pools.txt](pools.txt) and checks a construction covering all $3^{14}=4{,}782{,}969$ inputs. The two computations are independent. The [verification notes](VERIFICATION.md) explain both checks. This result has a paper proof with Python verification and no Lean certificate.

## Mixed groups

The [ten-row argument](rectangles.pdf) also gives a lower bound $\lceil23m/14\rceil-k$ for $k$ groups of five and $m-2k$ groups of three, one defective per group, for $0\le2k\le m\le18$. It is attained for $k\le2$. Run `python3 -B table.py` for all 100 pairs of parameters. See the [separate calculation](../quinary) for groups of four and five.
