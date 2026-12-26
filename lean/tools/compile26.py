"""Emit one theorem per bounded part of the strategy, then assemble them."""
from gen import header
def write(root,folder,prefix='Chunk',maxsize=370,per=9000):
    folder.mkdir(exist_ok=True,parents=True)
    blocks=[]
    big=[]
    def block(x):
        if x.size<=maxsize:
            s=f'u{len(blocks)}'
            blocks.append((x.size,f'theorem {s} : {x.goal()} :=\n  sound {x.term()} (by decide +kernel)\n'))
            return s
        names=[block(y) for y in x.kids]
        b,u,d,h,p=x.context
        if x.op=='ask':rule,dd,hh='splitRule',d,h-1
        elif x.op=='pin':rule,dd,hh='pinRule',d-1,h
        else:
            assert x.op=='pair'
            rule,dd,hh='pairRule',d-1,h-1
        name=f'b{len(big)}'
        args=' '.join(map(str,x.args))
        cert='' if x.op=='ask' else ' rfl'
        term=f'@{rule} {b} {u} {dd} {hh} {list(p)} {args}{cert} '+ ' '.join(names)
        big.append(f'theorem {name} : {x.goal()} :=\n  {term}\n')
        return name
    conclusion=block(root)
    print(len(blocks),len(big),flush=True)
    batches=[];batch=[];size=0
    for n,t in blocks:
        if n+size>per:
            batches.append(batch)
            batch=[];size=0
        batch.append(t)
        size+=n
    batches.append(batch)
    prev='Upper.Program'
    for i,batch in enumerate(batches):
        title=f'{prefix}{i:02d}'
        out=header.replace('Upper.Program',prev).replace('namespace HHW.Upper','namespace HHW.Upper.Cert')
        out+='set_option Elab.async false\n/- Generated proof fragment. Acceptance requires kernel reduction. -/\n'
        out+='\n'.join(batch)
        out+='\nend HHW.Upper.Cert\n'
        (folder/(title+'.lean')).write_text(out)
        prev='Upper.Proof.'+title
    out=header.replace('Upper.Program',prev).replace('namespace HHW.Upper','namespace HHW.Upper.Cert')
    out+='\n'.join(big)
    out+=f'\nend HHW.Upper.Cert\n\nnamespace HHW.Upper\n\n'
    out+=f'theorem seed : Solvable 26 8 23 := of_goal Cert.{conclusion}\n\n#print axioms seed\n\nend HHW.Upper\n'
    (folder.parent/'Certified.lean').write_text(out)
