"""Build the two sharp sets of 26-item path witnesses from shift.xz.

Run from the Lean project root. The first two trees supply the offset
for the 51 marked trees. Their first five all-positive continuations are
provided by the already checked Budget.JointFour and Budget.Nine proofs.
Each emitted code fragment and every connection is checked in Lean.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import sys
import array
import lzma
import hashlib
import argparse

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
        return (f"(expand (k' := {k}) (z' := {z}) (w' := 4) {self.name} "
                "(by decide) (by decide) (by decide))")


def combine(node, kids):
    if node.op == "ask":
        size = node.args[0].bit_count()
        if size > 4:
            raise ValueError("query too wide")
        charge = int(size > 2)
        return (charge + max(kids[0][0], kids[1][0]),
                max(kids[0][1], kids[1][1] + charge))
    return kids[0] if kids else (0, 0)


def profile(node):
    return combine(node, [profile(y) for y in node.kids])


def marked(data,offset,b,d,h,pools):
    from gen import answer, Plan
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
    p,j=walk(offset,(1<<b)-1,d,h,pools)
    return p,j


def masks(k,m):
    p = [7 << (3*i) for i in range(k)]
    for j in range(m):
        p.append((1<<(3*k+j)) | (1<<(0 if j==0 else 3*k+j-1)))
    return tuple(reversed(p))

def rows(filename):
    data=array.array("I")
    with lzma.open(filename,"rb") as f:
        data.frombytes(f.read())
    if sys.byteorder == "big":
        data.byteswap()
    assert data.itemsize==4
    i=2*(2*1562275-1)
    for k in range(1,8):
        for m in range(16-2*k):
            if m==0 and k<=5: continue
            tree,j=marked(data,i,26,8,23-k-m,masks(k,m))
            yield k,m,tree
            i=j
    assert i==len(data)


def emit(filename, output: Path, block_size=370, batch_size=9000):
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
            goal = f"goal {b} {u} {d} {h} {k} {z} 4 {list(ps)}"
            text = (f"theorem {name} : {goal} :=\n"
                    f"  sound {code} (by decide) (by decide +kernel)\n")
            fragments.append((x.size, text))
        else:
            children = [visit(y) for y in x.kids]
            key = x.context, x.op, x.args, tuple(children)
            if key in shared:
                return shared[key]
            k, z = combine(x, [(p.budget, p.positive) for p in children])
            goal = f"goal {b} {u} {d} {h} {k} {z} 4 {list(ps)}"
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
            term = (f"@{rule} {b} {u} {dd} {hh} {k} {z} 4 "
                    f"{list(ps)} {args} {side} {kids}")
            links.append(f"theorem {name} : {goal} :=\n  {term}\n")
        result = Proof(name, k, z)
        shared[key] = result
        return result


    roots = {}
    for i,j,plan in rows(filename):
        root = visit(plan)
        if root.budget+i > 9 or root.positive+i > 9:
            raise ValueError(f"budget failure at row {i},{j}")
        roots[i,j] = root
        print(f"{i} {j} {plan.size} instructions, charges {root.budget}/{root.positive}",flush=True)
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
        header = (f"import {prev}\n\nnamespace HHW.Budget.Joint.TightProof\n\n"
                  "set_option maxHeartbeats 60000000\n"
                  "set_option maxRecDepth 10000\n"
                  "set_option Elab.async false\n\n"
                  "/- Generated certificate. All reductions are checked by the kernel. -/\n")
        footer = "\nend HHW.Budget.Joint.TightProof\n"
        (output / f"{name}.lean").write_text(header + "\n".join(pieces) + footer + extra,
                                                encoding="utf-8")
        return "Budget." + name

    output.mkdir(parents=True, exist_ok=True)
    prev = "Budget.PathSeedBase"
    for j, pieces in enumerate(batches):
        prev = write(f"TightChunk{j:02d}", prev, pieces)
    for j in range(0, len(links), 600):
        prev = write(f"TightLink{j//600:02d}",prev,links[j:j+600])
    pieces = [f"""import {prev}
import Budget.JointFour

/-!
# Two sharp profiles for the positive triple and path states

For k from 1 to 5 and m=0, take the two already certified positive
continuations. Each of the remaining 51 states has a single width-four
strategy achieving both required budgets.
-/

namespace HHW.Budget.PathSeed

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def tight (k m : Nat) : Prop :=
  let P := Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))
  JointTree 4 (10-k) (9-k) (23-k-m) P ∧ JointTree 5 (9-k) (9-k) (23-k-m) P

private theorem pair_of_goals {{k m : Nat}} {{ps : List Nat}}
    (t : Joint.goal 26 67108863 8 (23-k-m) (10-k) (9-k) 4 ps)
    (u : Joint.goal 26 67108863 8 (23-k-m) (9-k) (9-k) 5 ps)
    (eq : maskList k m = ps) : tight k m := by
  have labels : Nine.labels 26 67108863 = List.range 26 := by decide +kernel
  unfold tight
  rw [eq,← labels]
  exact ⟨t,u⟩

private theorem common_goal {{k m b z : Nat}} {{ps : List Nat}}
    (t : Joint.goal 26 67108863 8 (23-k-m) b z 4 ps)
    (total : b ≤ 9-k) (positive : z ≤ 9-k)
    (eq : maskList k m = ps) : tight k m :=
  pair_of_goals (Joint.expand t (by omega) positive (Nat.le_refl _))
    (Joint.expand t total positive (by decide)) eq

"""]
    for i in range(1,8):
        for j in range(16-2*i):
            if j==0 and i<=5:
                pieces.append(f"""theorem pair_{i}_{j} : tight {i} {j} :=
  pair_of_goals Joint.Witness.c{93-i}
    (Joint.reuse Nine.Certificate.c{559-i} (by decide) (by decide) (by decide))
    (by decide +kernel)

""")
            else:
                ref = f"Joint.TightProof.{roots[i,j].name}"
                pieces.append(f"""theorem pair_{i}_{j} : tight {i} {j} :=
  common_goal {ref} (by decide) (by decide) (by decide +kernel)

""")
        cases = " ∨ ".join(f"m = {j}" for j in range(16-2*i))
        alts = " | ".join("rfl" for _ in range(16-2*i))
        pieces.append(f"""private theorem tight_{i} {{m : Nat}} (bound : m+2*{i} < 16) : tight {i} m := by
  rcases (by omega : {cases}) with {alts}
""")
        for j in range(16-2*i):
            pieces.append(f"  · exact pair_{i}_{j}\n")
        pieces.append("\n")
    pieces.append("""theorem both {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) : tight k m := by
  rcases (by omega : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
""")
    for i in range(1,8):
        pieces.append(f"  · exact tight_{i} bound\n")
    pieces.append("""
theorem row_four {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) :
    JointTree 4 (10-k) (9-k) (3*8-1-k-m)
      (Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))) :=
  (both hk le bound).1

theorem row_five {k m : Nat} (hk : 1 ≤ k) (le : k ≤ 7) (bound : m + 2*k < 16) :
    JointTree 5 (9-k) (9-k) (3*8-1-k-m)
      (Lower.Valid (List.range 26) 8 ((maskList k m).map (Nine.labels 26))) :=
  (both hk le bound).2

#print axioms both
#print axioms row_four
#print axioms row_five

end HHW.Budget.PathSeed
""")
    (output / "PathTight.lean").write_text("".join(pieces), encoding="utf-8")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree",type=Path)
    parser.add_argument("--output",type=Path,default=Path("Budget"))
    args=parser.parse_args()
    if not __debug__:
        raise RuntimeError("run Python without -O so generator checks remain enabled")
    sys.path.insert(0,str(Path.cwd()/"tools"))
    print("SHA-256 of compressed bundle",hashlib.sha256(args.tree.read_bytes()).hexdigest())
    emit(args.tree,args.output)


if __name__=="__main__":
    main()
