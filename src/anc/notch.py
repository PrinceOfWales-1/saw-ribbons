"""Cross-check the Appendix A table against the paper's finite data.
This is a finite audit, separate from Lean and from the upper-bound proof.
"""
from collections import Counter
from upper import expand, small

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

def table(k):
    n = 3*k
    fixed = [(0,0,0), (1,0,2), (2,n,2), (2,n+1,0), (3,n+1,0),
             (4,0,2), (5,n,0), (6,n+1,0)]
    for j in range(k):
        fixed.extend([(1,3*j+2,3), (3,3*j+1,0), (5,3*j,0), (7,3*j+2,3)])
    return set(fixed)

def audit(k):
    n = 3*k
    p = (n+1,1)
    tile = {(x,y) for x in range(n+1) for y in range(4)
            if int(x%3==2) <= y < int(x%3==2)+3} | {(n+1,0)}
    orientations = [lambda x,y:(x,y), lambda x,y:(-y,x), lambda x,y:(-x,-y),
                    lambda x,y:(y,-x), lambda x,y:(x,-y), lambda x,y:(y,x),
                    lambda x,y:(-x,y), lambda x,y:(-y,-x)]
    labels = dict((small if k<18 else expand)(k))
    legal = {}
    for d,rot in enumerate(orientations):
        cells = [rot(*point) for point in tile]
        for x,y in tile:
            u,v = rot(x,y)
            a,b = p[0]-u,p[1]-v
            if all((a+i,b+j) not in tile for i,j in cells):
                legal[d,x,y] = (d,a,b)
    assert set(legal)==table(k)
    assert len(set(legal.values()))==4*k+8==len(legal)
    levels = Counter(labels[m][0] for m in legal.values())
    assert levels=={1:2*k+5,2:k+2,4:k+1}
    if k==4:
        def occupied(motion):
            d,a,b=motion
            return {(a+i,b+j) for i,j in (orientations[d](x,y) for x,y in tile)}
        bad,good=(1,16,-1),(5,13,-5)
        q=(13,2)
        assert labels[bad]==(1,1,13,2) and p in occupied(bad) and q not in occupied(bad)
        candidates=[occupied(m) for m in labels if q in occupied(m)]
        assert len(candidates)==32 and all(c & occupied(bad) for c in candidates)
        assert {p,q} <= occupied(good) and labels[good][:2]==(4,-1)
        assert labels[5,5,-13][:2]==(4,2)
        from construction import patch
        assert (1,13,-5,5) in patch(4)
    top = [v for v in labels.values() if v[0]==5]
    assert len(top)==16 and all(v[2:]==p for v in top)
    print(k,len(legal),levels[1],levels[2],levels[3],levels[4],levels[5])

if __name__=="__main__":
    print("k total level1 level2 level3 level4 level5")
    for k in range(3,65):
        audit(k)
