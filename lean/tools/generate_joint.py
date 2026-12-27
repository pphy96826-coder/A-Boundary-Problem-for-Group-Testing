"""Check the positive large-test allowance of the width-four witness in Lean.

Run beside generate_nine.py with the same two trees and output directory.
The existing proofs are reused wherever the entire remaining total charge
is small enough. The Lean kernel checks every use of such a reference.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from generate_nine import emit


def joint(plan, shared: dict, output: Path) -> None:
    blocks, links, refs = [], [], {}
    words = 0
    verified = "(by decide) (by decide) (by decide)"

    def visit(x, k, z):
        nonlocal words
        if x.budget > k or x.width > 4:
            raise ValueError("witness exceeds a resource limit")
        code = x.term()
        b, u, d, h, ps = x.context
        ref = shared[x.context, code]
        if x.budget <= z:
            return f"(reuse Nine.{ref} {verified})"
        key = ref, k, z
        if key in refs:
            return refs[key]
        goal = f"goal {b} {u} {d} {h} {k} {z} 4 {list(ps)}"
        if x.size <= 370:
            name = f"p{len(blocks)}"
            text = (f"theorem {name} : {goal} :=\n"
                    f"  sound {code} (by decide) (by decide +kernel)\n")
            blocks.append(text)
            words += x.size
        else:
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
            kids = " ".join(visit(y, k-cost, z-i*cost) for i, y in enumerate(x.kids))
            name = f"c{len(links)}"
            args = " ".join(map(str, x.args))
            term = (f"@{rule} {b} {u} {dd} {hh} {k} {z} 4 "
                    f"{list(ps)} {args} {side} {kids}")
            links.append(f"theorem {name} : {goal} :=\n  {term}\n")
        refs[key] = name
        return name

    root = visit(plan, 10, 9)
    print(f"Joint proof adds {words} instructions, {len(blocks)} blocks, {len(links)} links")
    header = """import Budget.JointRules
import Budget.NineFour

namespace HHW.Budget.Joint.Witness

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate. Earlier total bounds imply many of the local positive bounds. -/
"""
    tail = f"""
end HHW.Budget.Joint.Witness

namespace HHW.Budget

/-- One strategy satisfies the three resource bounds on every path. -/
theorem joint26 : Joint 4 10 9 26 8 23 := Joint.of_goal Joint.Witness.{root}

theorem joint27 : Joint 4 10 9 27 9 25 :=
  Joint.pair (n := 25) (d := 8) (by decide)
    (JointTree.pair_only (by decide) (individual 0 25 9)) joint26

#print axioms joint26
#print axioms joint27

end HHW.Budget
"""
    output.mkdir(parents=True, exist_ok=True)
    text = header + "\n".join(blocks + links) + tail
    (output / "JointFour.lean").write_text(text, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("narrower", type=Path)
    parser.add_argument("--output", type=Path, default=Path("Budget"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run Python without -O so generator checks remain enabled")
    sys.path.insert(0, str(Path.cwd() / "tools"))
    from gen import build, read
    shared = {}
    # Reconstruct the names without changing the existing Lean certificates.
    with TemporaryDirectory() as temp:
        for index, path in enumerate([args.tree, args.narrower]):
            plan = build(read(path), 26, 8, 23)
            emit(plan, Path(temp), shared, second=bool(index))
    joint(plan, shared, args.output)


if __name__ == "__main__":
    main()
