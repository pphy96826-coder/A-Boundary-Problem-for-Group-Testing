"""Generate Lean certificates for the 5/9 and 4/10 width/budget witnesses.

Run in the Lean project with Python 3.10+ and pass the gzip-compressed
preorder trees (the 5/9 witness first). The second argument is optional.
The generator is untrusted. Every theorem is checked by the Lean kernel.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
from pathlib import Path
import sys


def profile(node):
    """Reconstructed masks may have shrunk. Charge their remaining widths."""
    width, budget = 2, 0
    for child in node.kids:
        cw, ck = profile(child)
        width, budget = max(width, cw), max(budget, ck)
    if node.op == "ask":
        size = node.args[0].bit_count()
        width = max(width, size)
        budget += int(size >= 3)
    node.width, node.budget = width, budget
    return width, budget


def emit(plan, output: Path, shared: dict, *, second: bool,
         block_size: int = 370, batch_size: int = 9000) -> None:
    stem = "NineFour" if second else "Nine"
    namespace = "Narrow" if second else "Certificate"
    first_import = "Budget.Nine" if second else "Budget.NineProgram"
    word, charge = ("four", "ten") if second else ("five", "nine")
    expected = (4, 10) if second else (5, 9)
    if profile(plan) != expected:
        raise ValueError(f"unexpected width and charge {(plan.width, plan.budget)}")
    fragments, links = [], []

    def compile_step(x, width, budget):
        if x.budget > budget or x.width > width:
            raise ValueError("subtree exceeds its allowance")
        # Reuse only the same program in exactly the same input state.
        code = x.term()
        key = x.context, code
        ref = shared.get(key)
        if ref is None:
            b, u, d, h, ps = x.context
            goal = f"goal {b} {u} {d} {h} {x.budget} {x.width} {list(ps)}"
            if x.size <= block_size:
                name = f"p{len(fragments)}"
                text = (f"theorem {name} : {goal} :=\n"
                        f"  sound {code} (by decide) (by decide +kernel)\n")
                fragments.append((x.size, text))
            else:
                remaining = x.budget
                if x.op == "ask":
                    rule, dd, hh = "splitRule", d, h-1
                    remaining -= int(x.args[0].bit_count() >= 3)
                    side = "(by decide +kernel)"
                elif x.op == "pin":
                    rule, dd, hh, side = "pinRule", d-1, h, "rfl"
                elif x.op == "pair":
                    rule, dd, hh, side = "pairRule", d-1, h-1, "(by decide) rfl"
                else:
                    raise ValueError(f"unexpected instruction {x.op}")
                kids = " ".join(compile_step(y, x.width, remaining) for y in x.kids)
                name = f"c{len(links)}"
                args = " ".join(map(str, x.args))
                term = (f"@{rule} {b} {u} {dd} {hh} {x.budget} {x.width} "
                        f"{list(ps)} {args} {side} {kids}")
                links.append(f"theorem {name} : {goal} :=\n  {term}\n")
            ref = f"{namespace}.{name}"
            shared[key] = ref
        if x.budget < budget or x.width < width:
            return (f"(expand (k' := {budget}) (w' := {width}) {ref} "
                    "(by decide) (by decide))")
        return ref

    final = compile_step(plan, *expected)
    print(f"{plan.size} instructions before sharing, {len(fragments)} subproofs, "
          f"{len(links)} connections")
    batches, counts = [[]], [0]
    for size, fragment in fragments:
        if counts[-1] and counts[-1] + size > batch_size:
            batches.append([])
            counts.append(0)
        batches[-1].append(fragment)
        counts[-1] += size
    print(f"{len(batches)} files with instruction counts {counts}")

    def write(path, dependency, declarations, extra=""):
        header = (f"import {dependency}\n\nnamespace HHW.Budget.Nine.{namespace}\n\n"
                  "set_option maxHeartbeats 20000000\n"
                  "set_option maxRecDepth 10000\n"
                  "set_option Elab.async false\n\n"
                  "/- Generated certificate. All reductions are checked by the kernel. -/\n")
        footer = f"\nend HHW.Budget.Nine.{namespace}\n"
        path.write_text(header + "\n".join(declarations) + footer + extra, encoding="utf-8")

    output.mkdir(parents=True, exist_ok=True)
    prev = first_import
    for j, declarations in enumerate(batches):
        name = f"{stem}Chunk{j:02d}"
        write(output / f"{name}.lean", prev, declarations)
        prev = "Budget." + name
    w, k = expected
    conclusion = ("\nnamespace HHW.Budget\n\n"
                  f"/-- One strategy has width at most {w} and uses at most {k} large tests on each path. -/\n"
                  f"theorem {word}26 : Capped {w} {k} 26 8 23 := Nine.of_goal Nine.{final}\n\n"
                  "/-- The leading pair and singleton preserve both bounds. -/\n"
                  f"theorem {word}27 : Capped {w} {k} 27 9 25 :=\n"
                  "  Capped.pair (n := 25) (d := 8) (by decide)\n"
                  f"    (CappedTree.pair_only (by decide) (individual 0 25 9)) {word}26\n\n"
                  f"theorem {charge}26 : Solvable {k} 26 8 23 := {word}26.forget\n"
                  f"theorem {charge}27 : Solvable {k} 27 9 25 := {word}27.forget\n\n"
                  f"#print axioms {word}26\n#print axioms {word}27\n"
                  f"#print axioms {charge}26\n#print axioms {charge}27\n\n"
                  "end HHW.Budget\n")
    write(output / f"{stem}.lean", prev, links, conclusion)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("narrower", nargs="?", type=Path)
    parser.add_argument("--output", type=Path, default=Path("Budget"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run Python without -O so generator checks remain enabled")
    sys.path.insert(0, str(Path.cwd() / "tools"))
    from gen import build, read
    shared = {}
    for index, path in enumerate([args.tree, args.narrower]):
        if path is None:
            continue
        with gzip.open(path, "rb") as source:
            digest = hashlib.sha256(source.read()).hexdigest()
        nodes = read(path)
        print(f"{len(nodes)} nodes, SHA-256 of decompressed tree {digest}")
        plan = build(nodes, 26, 8, 23)
        emit(plan, args.output, shared, second=bool(index))


if __name__ == "__main__":
    main()
