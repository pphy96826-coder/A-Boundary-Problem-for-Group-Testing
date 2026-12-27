"""Generate a kernel certificate for the suffix-fee witness.

Run alongside gen.py and generate_nine.py with the two original width
certificates and the new width-four tree. Every emitted theorem is checked
by Lean. Candidate program reconstruction is external to the kernel.
"""
from __future__ import annotations

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from gen import build, read
from generate_nine import emit, profile


def certify(plan, shared: dict, output: Path) -> None:
    blocks, links, refs = [], [], {}
    words = 0
    profile(plan)

    def visit(x, allowance):
        nonlocal words
        if x.width > 4 or allowance < 0:
            raise ValueError("witness exceeds a resource limit")
        code = x.term()
        b, u, d, h, ps = x.context
        ref = shared.get((x.context, code))
        if ref is not None and 2*x.budget <= allowance:
            return f"(reuse Nine.{ref} (by decide) (by decide))"
        key = x.context, code, allowance
        if key in refs:
            return refs[key]
        goal = f"goal {b} {u} {d} {h} {allowance} 4 {list(ps)}"
        if x.size <= 370:
            name = f"p{len(blocks)}"
            text = (f"theorem {name} : {goal} :=\n"
                    f"  sound {code} (by decide) (by decide +kernel)\n")
            blocks.append(text)
            words += x.size
        else:
            no = yes = allowance
            if x.op == "ask":
                rule, dd, hh = "splitRule", d, h-1
                if x.args[0].bit_count() >= 3:
                    yes -= 2
                    if allowance % 2 == 0 and allowance != 2:
                        no -= 1
                side = "(by decide +kernel)"
            elif x.op == "pin":
                rule, dd, hh, side = "pinRule", d-1, h, "rfl"
            elif x.op == "pair":
                rule, dd, hh, side = "pairRule", d-1, h-1, "(by decide) rfl"
            else:
                raise ValueError(f"unexpected instruction {x.op}")
            kids = " ".join(visit(y, yes if i else no) for i, y in enumerate(x.kids))
            name = f"c{len(links)}"
            args = " ".join(map(str, x.args))
            term = (f"@{rule} {b} {u} {dd} {hh} {allowance} 4 "
                    f"{list(ps)} {args} {side} {kids}")
            links.append(f"theorem {name} : {goal} :=\n  {term}\n")
        refs[key] = name
        return name

    root = visit(plan, 18)
    print(f"Schedule adds {words} instructions, {len(blocks)} blocks, {len(links)} links")
    header = """import Budget.ScheduleRules
import Budget.NineFour

namespace HHW.Budget.FirstNegative.Schedule.Witness

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated certificate for all suffix counts other than one. -/
"""
    tail = f"""
end HHW.Budget.FirstNegative.Schedule.Witness

namespace HHW.Budget.FirstNegative

theorem exceptional26 : Metered exceptLast 4 18 26 8 23 :=
  Schedule.of_goal Schedule.Witness.{root}

theorem exceptional27 : Metered exceptLast 4 18 27 9 25 :=
  Metered.pair (n := 25) (d := 8) (by decide)
    (Metered.individual (by decide)) exceptional26

#print axioms exceptional26
#print axioms exceptional27

end HHW.Budget.FirstNegative
"""
    output.mkdir(parents=True, exist_ok=True)
    text = header + "\n".join(blocks + links) + tail
    (output / "ScheduleWitness.lean").write_text(text, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("narrower", type=Path)
    parser.add_argument("schedule", type=Path)
    parser.add_argument("--output", type=Path, default=Path("Budget"))
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run Python without -O so generator checks remain enabled")
    shared = {}
    with TemporaryDirectory() as temp:
        for index, path in enumerate([args.tree, args.narrower]):
            emit(build(read(path), 26, 8, 23), Path(temp), shared, second=bool(index))
    certify(build(read(args.schedule), 26, 8, 23), shared, args.output)


if __name__ == "__main__":
    main()
