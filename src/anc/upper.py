"""Independent checker for a symbolic elimination certificate.
Use Python without -O. For the transfer argument see the accompanying paper."""
import json
from pathlib import Path
from itertools import product
if not __debug__:raise SystemExit('Run with assertions enabled.')
here=Path(__file__).resolve().parent
rules=json.loads((here/'rules.json').read_text())
def expand(k):
    assert k>=18
    for row in rules:
        assert len(row)==17 and all(type(v)==int for v in row)
        d,a,b,e,c,f,g,l,u,v,w,p,q,r,m,n,o=row
        assert 0<=d<8 and 1<=l<=5
        assert (e,g) in ((0,0),(1,0),(0,1))
        assert -7<=b<=10 and -7<=f<=10
        if e:assert 8<=b<=10
        if g:assert 8<=f<=10
        assert (u,v,w)==(0,0,-1) or (0<=u<=1 and 0<=v<=1 and 1<=w<=8)
        assert p%3==m%3==0 and q in [0,3] and n in [0,3]
        assert abs(r)<=13 and abs(o)<=13
        for i in range(k-5 if e+g else 1):
            yield (d,3*a*k+b+3*e*i,3*c*k+f+3*g*i), (l,u*k+v*i+w,p*k+q*i+r,m*k+n*i+o)
def small(k):
    for line in (here/'small.txt').read_text().splitlines():
        h,d,x,y,l,s,px,py=map(int,line.split())
        if k==h:yield (d,x,y),(l,s,px,py)
def turn(d,x,y):
    if d>=4:y=-y
    return ((x,y),(-y,x),(-x,-y),(y,-x))[d%4]
def inverse(d,x,y):
    e=d if d>=4 else (-d)%4
    return (e,*turn(e,-x,-y))
def check(k,source,announce=True,tile=None):
    # Columns repeat at offsets 0,0,1. The last full column is followed by a one-cell tip.
    t={(x,y+int(x%3==2)) for x in range(3*k+1) for y in range(3)}|{(3*k+1,0)}
    if tile is not None:t=tile
    hood={(x+u,y+v) for x,y in t for u,v in product([-1,0,1],repeat=2)}-t
    ruleset={}
    for h,info in source(k):
        assert h not in ruleset
        l,s,px,py=info
        assert 1<=l<=5 and (s==-1 or s>=1)
        if s>0:assert (px,py) in hood,(k,h,info)
        ruleset[h]=info
    clash=[];cover={p:[] for p in hood}
    for d in range(8):
        body=[turn(d,x,y) for x,y in t]
        bad={(x-a,y-b) for x,y in t for a,b in body}
        touch={(x-a,y-b) for x,y in hood for a,b in body}-bad
        assert touch=={(x,y) for e,x,y in ruleset if d==e},(k,d)
        clash.append(bad)
        for x,y in touch:
            for a,b in body:
                p=x+a,y+b
                if p in cover:cover[p].append((d,x,y))
    checks=0
    for A,(l,s,px,py) in ruleset.items():
        d,x,y=A
        if s==-1:
            L,S,_,_=ruleset[inverse(*A)]
            assert l<5 and L==l and S>0
            continue
        anti=d if d>=4 else (-d)%4
        for B in cover[px,py]:
            L,S,_,_=ruleset[B]
            if L<l or (L==l and 0<S<s):continue
            assert A!=B,(k,A,px,py)
            e,X,Y=B
            z=((e-d if d<4 else d-e)%4)+4*((d>=4)!=(e>=4))
            shift=turn(anti,X-x,Y-y)
            checks+=1
            if shift in clash[z]:continue
            other=ruleset.get((z,*shift))
            assert other is not None and other[0]<l,(k,A,(l,s,px,py),B,ruleset[B],z,shift,other)
    if announce:print(k,len(t),len(ruleset),checks,'OK',flush=True)
if __name__=='__main__':
    for k in range(3,18):check(k,small)
    for k in range(18,65):check(k,expand)

