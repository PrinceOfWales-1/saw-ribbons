"""Exact coefficient audit for scheme(k). Only integer affine expressions,
literal finite loops and unconditional yields are allowed. No sampling."""
import ast
from pathlib import Path

def evaluate(t,env):
    if isinstance(t,ast.Constant) and type(t.value) is int: return (0,t.value)
    if isinstance(t,ast.Name): return env[t.id]
    if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):
        a,b=evaluate(t.operand,env)
        return (-a,-b)
    if isinstance(t,ast.BinOp):
        a,b=evaluate(t.left,env)
        c,d=evaluate(t.right,env)
        if isinstance(t.op,ast.Add): return a+c,b+d
        if isinstance(t.op,ast.Sub): return a-c,b-d
        if isinstance(t.op,ast.Mult) and a*c==0: return a*d+b*c,b*d
    raise ValueError("Unsupported expression: "+ast.dump(t))

def record(t,env):
    assert isinstance(t,ast.Tuple)
    return tuple(evaluate(e,env) for e in t.elts)

def rows():
    tree=ast.parse(Path(__file__).with_name('construction.py').read_text('utf-8-sig'))
    f,=[x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=='scheme']
    assert len(f.args.args)==1 and f.args.args[0].arg=='k' and not f.decorator_list
    env={'k':(1,0)}
    def emit(t):
        assert isinstance(t,ast.Expr) and isinstance(t.value,ast.Yield)
        (ar,r),x,y,(ad,d),c=record(t.value.value,env)
        assert ar==ad==0 and 0<=r<=4 and 0<=d<8
        assert max(abs(x[0]),abs(y[0]))<=6 and x[0]%3==y[0]%3==0 and max(abs(x[1]),abs(y[1]))<=11
        assert c in ((0,1),(1,-3),(1,-1),(1,0),(1,1))
        return (r,*x,*y,d,*c)
    for t in f.body:
        if isinstance(t,ast.Assign):
            key,=t.targets
            assert isinstance(key,ast.Name) and key.id=='n'
            env['n']=evaluate(t.value,env)
        elif isinstance(t,ast.For):
            assert isinstance(t.iter,ast.List) and not t.orelse and len(t.body)==1
            assert isinstance(t.target,ast.Tuple)
            names=[x.id for x in t.target.elts]
            assert names==['x','y','d']
            for v in t.iter.elts:
                env.update(zip(names,record(v,env),strict=True))
                yield emit(t.body[0])
        else:
            yield emit(t)

def audit(announce=True):
    if not __debug__:raise SystemExit('Use Python with assertions enabled.')
    table=list(rows())
    lines=Path(__file__).with_name('placements.tsv').read_text('ascii').splitlines()[1:]
    assert table==[tuple(map(int,line.split())) for line in lines]
    assert len(table)==54
    for r in range(5):
        R=[row for row in table if row[0]==r]
        m=sum(row[6] for row in R)
        b=sum(row[7] for row in R)
        assert (m,b)==[(0,1),(0,5),(1,5),(3,9),(8,14)][r]
        if announce: print("layer",r,"rows",len(R),"copies",m,"* k +",b)
    if announce: print("All 54 coefficient rows match the source. No finite interpolation used.")

    return table

if __name__=='__main__':
    audit()
