"""Convert the 29-item width-three tree into kernel-checked Lean programs.

Run from the Lean project root with Python 3.10 or newer. The generator
shares identical subprograms and computes upper bounds for the two
large-test counters. Lean checks all the emitted declarations.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import gzip
import hashlib
from pathlib import Path
import sys


@dataclass(frozen=True)
class Proof:
    name: str
    budget: int
    positive: int

    def at(self, k, z):
        if self.budget > k or self.positive > z:
            raise ValueError("insufficient allowance")
        if (self.budget, self.positive) == (k, z):
            return self.name
        return (f"(expand (k' := {k}) (z' := {z}) (w' := 3) {self.name} "
                "(by decide) (by decide) (by decide))")


def combine(node, kids):
    if node.op == "ask":
        size = node.args[0].bit_count()
        if size > 3:
            raise ValueError("query too wide")
        charge = int(size > 2)
        return (charge + max(kids[0][0], kids[1][0]),
                max(kids[0][1], kids[1][1] + charge))
    return kids[0] if kids else (0, 0)


def profile(node):
    return combine(node, [profile(y) for y in node.kids])


def emit(plan, output: Path, block_size=370, batch_size=9000):
    fragments, links, shared = [], [], {}

    def visit(x):
        b, u, d, h, ps = x.context
        if x.size <= block_size:
            code = x.term()
            key = x.context, x.op, code
            if key in shared:
                return shared[key]
            k, z = profile(x)
            name = f"p{len(fragments)}"
            goal = f"goal {b} {u} {d} {h} {k} {z} 3 {list(ps)}"
            text = (f"theorem {name} : {goal} :=\n"
                    f"  sound {code} (by decide) (by decide +kernel)\n")
            fragments.append((x.size, text))
        else:
            children = [visit(y) for y in x.kids]
            key = x.context, x.op, x.args, tuple(children)
            if key in shared:
                return shared[key]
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
        shared[key] = result
        return result

    root = visit(plan)
    print(f"{plan.size} instructions, {len(fragments)} blocks, {len(links)} links")
    print(f"Large tests at most {root.budget}, positive ones at most {root.positive}")
    batches, counts = [[]], [0]
    for size, text in fragments:
        if counts[-1] and counts[-1] + size > batch_size:
            batches.append([])
            counts.append(0)
        batches[-1].append(text)
        counts[-1] += size
    print(f"{len(counts)} batches with {sum(counts)} instructions")

    def write(name, prev, pieces, extra=""):
        header = (f"import {prev}\n\nnamespace HHW.Budget.Joint.TripleProof\n\n"
                  "set_option maxHeartbeats 30000000\n"
                  "set_option maxRecDepth 10000\n"
                  "set_option Elab.async false\n\n"
                  "/- Generated certificate. All reductions are checked by the kernel. -/\n")
        footer = "\nend HHW.Budget.Joint.TripleProof\n"
        (output / f"{name}.lean").write_text(header + "\n".join(pieces) + footer + extra,
                                                encoding="utf-8")
        return "Budget." + name

    output.mkdir(parents=True, exist_ok=True)
    prev = "Budget.JointRules"
    for j, pieces in enumerate(batches):
        prev = write(f"TripleChunk{j:02d}", prev, pieces)
    k, z = root.budget, root.positive
    tail = f"""
namespace HHW.Budget

/-- A single width-three strategy with both charge bounds. -/
theorem triple29 : Joint 3 {k} {z} 29 9 26 := Joint.of_goal Joint.TripleProof.{root.name}

theorem triple30 : Joint 3 {k} {z} 30 10 28 :=
  Joint.pair (n := 28) (d := 9) (by decide)
    (JointTree.pair_only (by decide) (individual 0 28 10)) triple29

#print axioms triple29
#print axioms triple30

end HHW.Budget
"""
    write("Triples", prev, links, tail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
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
    emit(plan, args.output)


if __name__ == "__main__":
    main()
