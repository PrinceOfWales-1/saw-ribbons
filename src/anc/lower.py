"""Finite base checks for the parametric construction. See the accompanying paper."""
from itertools import product
from construction import base, patch
from audit_rows import audit
if not __debug__:raise SystemExit('Run with assertions enabled.')
def move(t,x,y,d):
    assert 0<=d<8
    rot=((1,0),(0,1),(-1,0),(0,-1))
    a,b=rot[d%4]
    c,e=rot[(d+(-1 if d>=4 else 1))%4]
    return {(x+a*i+c*j,y+b*i+e*j) for i,j in t}
def grow(t):
    return {(x+dx,y+dy) for x,y in t for dx,dy in product([-1,0,1],repeat=2)}-t
def edge_connected(cells):
    unseen=cells.copy()
    stack=[unseen.pop()]
    while stack:
        x,y=stack.pop()
        for p in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
            if p in unseen:
                unseen.remove(p)
                stack.append(p)
    return not unseen

def calc(k,table):
    p=patch(k)
    if k>=4:
        # Check the placements actually tested against the symbolic table.
        assert p==[(r,a*k+b+3*j*(d%2),c*k+f+3*j*(1-d%2),d)
                   for r,a,b,c,f,d,g,h in table for j in range(g*k+h)]
    assert len(p)==(72 if k==3 else 12*k+34)
    t=base(k)
    assert len(t)==9*k+4
    return validate(t,p)
def validate(t,p):
    assert p[0]==(0,0,0,0) and all(0<=l<=4 and 0<=d<8 for l,x,y,d in p)
    assert sum(r==0 for r,x,y,d in p)==1
    A=set()
    for r in range(5):
        prior=A.copy()
        h=grow(prior)
        for l,x,y,d in p:
            if l!=r:continue
            b=move(t,x,y,d)
            assert A.isdisjoint(b) and (not r or h&b)
            A.update(b)
        assert h<=A
        assert edge_connected(A)
        # E and V count the unique edges and vertices in the union of closed squares.
        F=len(A)
        R={(x+1,y) for x,y in A}
        B={(x,y+1) for x,y in A}
        E=len(A|R)+len(A|B)
        D={(x+1,y+1) for x,y in A}
        # Exactly two diagonally opposite incident squares give a pinch.
        assert (A&D)<=(R|B) and (R&B)<=(A|D)
        V=len(A|R|B|D)
        assert V-E+F==1
    return len(p),len(A)

if __name__=='__main__':
    table=audit(announce=False)
    for k in range(3,43):print(k,*calc(k,table),flush=True)
