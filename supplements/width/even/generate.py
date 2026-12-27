"""Recreate Budget/SmallEven*.lean beside a Lean project using its tree translator.

Run from a directory containing lean/tools/gen.py, or pass --lean <path>.
This optional generator is outside the logical basis of the certificates.
"""
from __future__ import annotations
import argparse
import array
import lzma
import math
from pathlib import Path
import sys


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, default=Path('lean'))
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Do not use -O')
    sys.path.insert(0, str(args.lean.resolve() / 'tools'))
    from gen import build
    from generate_nine import profile

    pieces, links, roots, seen = [], [], [], {}

    def compile_plan(node, upper):
        code = node.term()
        key = node.context, code
        k = node.budget
        assert k <= upper and node.width <= 3
        if key not in seen:
            n, u, d, h, pools = node.context
            goal = f'goal {n} {u} {d} {h} {k} 3 {list(pools)}'
            if node.size <= 370:
                name = f'p{len(pieces)}'
                text = (f'theorem {name} : {goal} :=\n'
                        f'  sound {code} (by decide) (by decide +kernel)\n')
                pieces.append((node.size, text))
            else:
                if node.op == 'ask':
                    rule = 'splitRule'
                    dd, hh = d, h-1
                    side = '(by decide +kernel)'
                    left = k - (node.args[0].bit_count() >= 3)
                elif node.op == 'pin':
                    rule, dd, hh, side, left = 'pinRule', d-1, h, 'rfl', k
                elif node.op == 'pair':
                    rule, dd, hh, side, left = 'pairRule', d-1, h-1, '(by decide) rfl', k
                else:
                    raise ValueError(node.op)
                children = ' '.join(compile_plan(child, left) for child in node.kids)
                name = f'c{len(links)}'
                params = ' '.join(map(str, node.args))
                term = f'@{rule} {n} {u} {dd} {hh} {k} 3 {list(pools)} {params} {side} {children}'
                links.append(f'theorem {name} : {goal} :=\n  {term}\n')
            seen[key] = name
        ref = seen[key]
        if k < upper:
            return f"(expand (k' := {upper}) (w' := 3) {ref} (by decide) (by decide))"
        return ref

    archive = Path(__file__).with_name('trees.xz')
    with lzma.open(archive, 'rb') as inp:
        for d in range(1, 8):
            n, h = 3*d + 4, 3*d
            raw = array.array('I')
            assert raw.itemsize == 4
            raw.frombytes(inp.read(4 * (2 * math.comb(n, d) - 1)))
            if sys.byteorder == 'big':
                raw.byteswap()
            plan = build(raw, n, d, h)
            width, budget = profile(plan)
            assert width == 3 and budget <= h
            ref = compile_plan(plan, budget)
            roots.append(f'theorem tree{d} : Capped 3 {budget} {n} {d} {h} :=\n'
                         f'  Nine.of_goal Nine.EvenSeeds.{ref}\n')
            print(f'n={n} d={d} length={plan.size} budget={budget}')
        assert not inp.read(1)

    chunks, lengths = [[]], [0]
    for length, piece in pieces:
        if lengths[-1] + length > 9000:
            chunks.append([])
            lengths.append(0)
        chunks[-1].append(piece)
        lengths[-1] += length
    print(f'{len(pieces)} pieces, {len(links)} compositions, chunk lengths {lengths}')
    args.output.mkdir(parents=True, exist_ok=True)

    def write(stem, dep, proofs, extra=''):
        text = f"""import {dep}

namespace HHW.Budget.Nine.EvenSeeds

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

/- Generated from the seven trees on the n = 3d + 4 line. -/
""" + '\n'.join(proofs) + '\nend HHW.Budget.Nine.EvenSeeds\n' + extra
        (args.output / f'{stem}.lean').write_text(text, encoding='utf-8')
        return 'Budget.' + stem

    dep = 'Budget.NineProgram'
    for i, chunk in enumerate(chunks):
        dep = write(f'SmallEvenChunk{i:02d}', dep, chunk)
    examples = '\n'.join(f'  · exact tree{d}.weaken (by decide)' for d in range(1, 8))
    extra = """
namespace HHW.Budget.SmallEven

""" + '\n'.join(roots) + """
/-- At most three items per query suffice at the first seven points
    four items beyond the one-third diagonal. -/
theorem seed {d : Nat} (hd : 1 ≤ d) (hi : d ≤ 7) :
    Capped 3 (3*d) (3*d+4) d (3*d) := by
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
""" + examples + """

#print axioms seed
end HHW.Budget.SmallEven
"""
    write('SmallEven', dep + '\nimport Budget.CapStep', links, extra)


if __name__ == '__main__':
    main()
