"""Rebuild the two conditional certificates from nine.xz.

The compiler mirrors lean/tools/gen.py with an initial list of positive
pools. Only the emitted Lean declarations participate in the proof.
"""
from __future__ import annotations

import argparse
import array
import lzma
from math import comb
from pathlib import Path
import sys

def build(data,b,d,h,marks):
    from gen import Plan, answer
    def skip(i):
        k=1
        while k:
            k+=1 if data[i] else -1
            i+=1
        return i
    def walk(idx,u,d,h,ps):
        n=u.bit_count()
        state=(b,u,d,h,ps)
        if h>=n-1 or 2*h+3>=n+3*d or d==0:
            return Plan(state,'done'),skip(idx)
        p=tuple(sorted(set(x&u for x in ps)))
        p=tuple(x for x in p if all(x==y or x&y!=y for y in p))
        assert d>0 and h>=0 and 0 not in p
        for s in p:
            if s.bit_count()==1:
                child,j=walk(idx,u^s,d-1,h,tuple(x for x in ps if not (x&s)))
                return Plan(state,'pin',(s.bit_length()-1,),(child,)),j
        if not data[idx]:
            w=answer(d,u,p)
            assert w is not None
            return Plan(state,'answer',(w,)),idx+1
        q=data[idx]&u
        assert q
        if q.bit_count()==1:
            for s in p:
                if q&s and s.bit_count()==2 and sum(bool(y&s) for y in p)==1:
                    child,j=walk(skip(idx+1),u^q,d-1,h-1,tuple(x for x in ps if not (s&x)))
                    return Plan(state,'pair',(q.bit_length()-1,(q^s).bit_length()-1),(child,)),j
        no,j=walk(idx+1,u^q,d,h-1,ps)
        yes,k=walk(j,u,d,h-1,(q,)+ps)
        return Plan(state,'ask',(q,),(no,yes)),k
    p,j=walk(0,(1<<b)-1,d,h,marks)
    assert j==len(data)
    return p

def emit(plans, output: Path, block_size=370, batch_size=9000):
    from generate_triples import combine, profile, Proof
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


    roots = []
    for k, plan in plans:
        root = visit(plan)
        n, u, d, h, ps = plan.context
        roots.append(f"theorem cond{k} : goal {n} {u} {d} {h} {root.budget} {root.positive} 3 {list(ps)} := {root.name}\n")
        print(f"k={k} program={plan.size} budget={root.budget} positive={root.positive}")
    print(f"{len(fragments)} blocks, {len(links)} connections")
    batches, counts = [[]], [0]
    for size, text in fragments:
        if counts[-1] and counts[-1] + size > batch_size:
            batches.append([])
            counts.append(0)
        batches[-1].append(text)
        counts[-1] += size
    print(f"{len(counts)} batches with {sum(counts)} instructions")

    def write(name, prev, pieces, extra=""):
        header = (f"import {prev}\n\nnamespace HHW.Budget.Joint.WidthSparseCertificates\n\n"
                  "set_option maxHeartbeats 30000000\n"
                  "set_option maxRecDepth 10000\n"
                  "set_option Elab.async false\n\n"
                  "/- Generated certificate. All reductions are checked by the kernel. -/\n")
        footer = "\nend HHW.Budget.Joint.WidthSparseCertificates\n"
        (output / f"{name}.lean").write_text(header + "\n".join(pieces) + footer + extra,
                                                encoding="utf-8")
        return "Budget." + name

    output.mkdir(parents=True, exist_ok=True)
    prev = "Budget.JointRules"
    for j, pieces in enumerate(batches):
        prev = write(f"WidthSparseChunk{j:02d}", prev, pieces)

    write("WidthSparseCertificates", prev, links + roots)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", type=Path, default=Path("lean"))
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Do not use -O")
    sys.path.insert(0, str(args.lean.resolve() / "tools"))
    plans = []
    with lzma.open(Path(__file__).with_name("nine.xz")) as source:
        for k in (7, 8):
            count = sum((-1)**i * comb(k,i) * comb(29-3*i,9) for i in range(k+1))
            data = array.array("I")
            assert data.itemsize == 4
            data.frombytes(source.read(4*(2*count-1)))
            if sys.byteorder == "big":
                data.byteswap()
            marks = tuple(7 << (3*j) for j in reversed(range(k)))
            plans.append((k, build(data,29,9,26-k,marks)))
        assert not source.read(1)
    emit(plans, args.output)


if __name__ == "__main__":
    main()
