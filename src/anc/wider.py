"""Verify the four finite examples of the wider ribbon construction."""
import json
from upper import check,here
from lower import validate
def wide(w,k):
    h=w*k+w-2
    return {(x,y+int(x%w==w-1)) for x in range(h) for y in range(w)}|{(h,0)}
def contacts(n):
    for row in (here/"widths.txt").read_text().splitlines():
        h,d,x,y,l,s,u,v=map(int,row.split())
        if h==n:yield (d,x,y),(l,s,u,v)
if __name__=="__main__":
    cases=json.loads((here/"wider.json").read_text())
    for w,k in [(4,3),(4,4),(4,5),(5,3)]:
        t=wide(w,k)
        n=w*w*k+(w-1)**2
        assert len(t)==n
        p=[tuple(z) for z in cases[str(n)]]
        print(w,k,n,*validate(t,p))
        check(n,contacts,tile=t)
