"""Certify a smaller pair of triple budgets on 29 items.

Run at the Lean project root with the earlier TripleChunk*.lean and
Triples.lean available in --basis. Equal candidate states can use those
proofs when both of their bounds fit the current allowances. This means
the certified strategy may differ from the tree supplied as input.
Every reuse and every additional program is checked by the Lean kernel.
"""
from __future__ import annotations

import argparse
import ast
from collections import defaultdict
import gzip
import hashlib
from pathlib import Path
import re
import sys

from generate_triples import Proof, combine, profile


def existing_proofs(directory: Path):
    header = re.compile(
        r"theorem ([pc][0-9]+) : goal 29 ([0-9]+) ([0-9]+) ([0-9]+) "
        r"([0-9]+) ([0-9]+) 3 (\[.*\]) :=\n")
    proofs = defaultdict(list)
    sources = sorted(directory.glob("TripleChunk*.lean")) + [directory / "Triples.lean"]
    for path in sources:
        with path.open(encoding="utf-8") as stream:
            for line in stream:
                match = header.fullmatch(line)
                if match is None:
                    continue
                name, u, d, h, k, z, pools = match.groups()
                context = 29, int(u), int(d), int(h), tuple(ast.literal_eval(pools))
                proofs[context].append(Proof(f"TripleProof.{name}", int(k), int(z)))
    if not proofs:
        raise ValueError("no width-three proof declarations in --basis")
    return proofs


def emit(plan, basis: Path, output: Path, block_size=370, batch_size=9000):
    proofs = existing_proofs(basis)
    fragments, links = [], []
    reused = 0

    def visit(x):
        nonlocal reused
        b, u, d, h, ps = x.context
        known = proofs[x.context]
        if known:
            k, z = profile(x)
            fits = [p for p in known if p.budget <= k and p.positive <= z]
            if fits:
                reused += x.size
                return min(fits, key=lambda p: (p.budget, p.positive, p.name))
        if x.size <= block_size:
            k, z = profile(x)
            name = f"p{len(fragments)}"
            goal = f"goal {b} {u} {d} {h} {k} {z} 3 {list(ps)}"
            text = (f"theorem {name} : {goal} :=\n"
                    f"  sound {x.term()} (by decide) (by decide +kernel)\n")
            fragments.append((x.size, text))
        else:
            children = [visit(y) for y in x.kids]
            k, z = combine(x, [(p.budget, p.positive) for p in children])
            goal = f"goal {b} {u} {d} {h} {k} {z} 3 {list(ps)}"
            if x.op == "ask":
                rule, dd, hh = "splitRule", d, h-1
                cost = int(x.args[0].bit_count() >= 3)
                side = "(by decide +kernel)"
            elif x.op == "pin":
                rule, dd, hh, cost, side = "pinRule", d-1, h, 0, "rfl"
            elif x.op == "pair":
                rule, dd, hh, cost, side = "pairRule", d-1, h-1, 0, "(by decide) rfl"
            else:
                raise ValueError(f"unexpected instruction {x.op}")
            kids = " ".join(y.at(k-cost, z-i*cost) for i, y in enumerate(children))
            name = f"c{len(links)}"
            args = " ".join(map(str, x.args))
            term = (f"@{rule} {b} {u} {dd} {hh} {k} {z} 3 "
                    f"{list(ps)} {args} {side} {kids}")
            links.append(f"theorem {name} : {goal} :=\n  {term}\n")
        result = Proof(name, k, z)
        known.append(result)
        return result

    root = visit(plan)
    print(f"{plan.size} instructions, {reused} covered by available declarations")
    print(f"Large tests at most {root.budget}, positive ones at most {root.positive}")
    batches, counts = [[]], [0]
    for size, text in fragments:
        if counts[-1] and counts[-1] + size > batch_size:
            batches.append([])
            counts.append(0)
        batches[-1].append(text)
        counts[-1] += size
    assert sum(counts) + len(links) + reused == plan.size
    print(f"{len(counts)} batches with {sum(counts)} new instructions, "
          f"{len(fragments)} blocks and {len(links)} links")

    def write(name, prev, pieces, extra=""):
        header = (f"import {prev}\n\nnamespace HHW.Budget.Joint.CompactProof\n\n"
                  "set_option maxHeartbeats 30000000\n"
                  "set_option maxRecDepth 10000\n"
                  "set_option Elab.async false\n\n"
                  "/- Generated certificate. All reductions are checked by the kernel. -/\n")
        footer = "\nend HHW.Budget.Joint.CompactProof\n"
        (output / f"{name}.lean").write_text(header + "\n".join(pieces) + footer + extra,
                                                encoding="utf-8")
        return "Budget." + name

    output.mkdir(parents=True, exist_ok=True)
    prev = "Budget.Triples"
    for j, pieces in enumerate(batches):
        prev = write(f"CompactChunk{j:02d}", prev, pieces)
    k, z = root.budget, root.positive
    path = f"Joint.{root.name}" if "." in root.name else f"Joint.CompactProof.{root.name}"
    tail = f"""
namespace HHW.Budget

/-- A width-three strategy with improved simultaneous bounds. -/
theorem compact29 : Joint 3 {k} {z} 29 9 26 := Joint.of_goal {path}

theorem compact30 : Joint 3 {k} {z} 30 10 28 :=
  Joint.pair (n := 28) (d := 9) (by decide)
    (JointTree.pair_only (by decide) (individual 0 28 10)) compact29

variable {{n d : Nat}}

theorem compact_region (range : 10 ≤ d ∨ d+20 ≤ n) :
    Joint 3 {k} {z} n d (min (n-1) ((n+3*d-1)/2-1)) :=
  Joint.region (j := 10) (by decide) (by decide) compact30 range

theorem compact_even (enough : d+20 ≤ n) (even : (n-d)%2 = 0) :
    Joint 3 {k} {z} n d ((n+3*d)/2-2) :=
  (compact_region (.inr enough)).lift (by omega)

theorem compact_diagonal (hd : 10 ≤ d) : Joint 3 {k} {z} (3*d) d (3*d-2) :=
  (compact_region (.inl hd)).lift (by omega)

#print axioms compact29
#print axioms compact30
#print axioms compact_region
#print axioms compact_even
#print axioms compact_diagonal

end HHW.Budget
"""
    write("CompactTriples", prev + "\nimport Budget.JointGrowth", links, tail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("--basis", type=Path, default=Path("Budget"))
    parser.add_argument("--output", type=Path, default=Path("Budget"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run Python without -O so generator checks remain enabled")
    sys.path.insert(0, str(Path.cwd() / "tools"))
    from gen import build, read
    with gzip.open(args.tree, "rb") as source:
        digest = hashlib.sha256(source.read()).hexdigest()
    print(f"SHA-256 of decompressed tree {digest}")
    plan = build(read(args.tree), 29, 9, 26)
    emit(plan, args.basis, args.output)


if __name__ == "__main__":
    main()
