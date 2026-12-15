"""Parametric ribbon and placement lists. A group has fields
(layer, starting x, starting y, orientation, number of copies).
Increase y by 3 after each horizontal copy, x by 3 after each vertical one.
The main scheme is used for k >= 4. k = 3 has a separate explicit patch.
"""
from pathlib import Path
def base(k):
    return {(x,y+x%3//2) for x in range(3*k+1) for y in range(3)}|{(3*k+1,0)}
def scheme(k):
    n=3*k
    yield 0,0,0,0,1
    for x,y,d in [(0,3,0),(0,-3,0),(n+1,-5,5),(-1,1,2),(-1,4,2)]:yield 1,x,y,d,1
    for x,y,d in [(0,-6,0),(n+2,n-4,0),(-1,-2,2),(-1,7,2),(n+2,-6,3),(n+4,-5,5),(n+1,n-3,6),(-n-2,n-3,7)]:yield 2,x,y,d,1
    yield 2,0,6,0,k-3
    for x,y,d in [(n+2,n-1,0),(-n-3,n-2,1),(-n-3,-4,2),(2*n+4,-n-7,2),(n+5,-6,3),(2*n+4,n-4,3),(-n-2,-5,4),(2*n+3,n-3,5),(n+1,n,6),(-n-5,n-3,7),(0,2*n-1,7),(n+3,-n-8,7)]:yield 3,x,y,d,1
    yield 3,-1,10,2,k-3
    yield 3,-1,-n-7,5,k+1
    yield 3,n+7,-5,5,k-1
    for x,y,d in [(2*n+4,2*n-2,0),(2*n+5,-n-11,0),(2*n+5,-n-8,0),(-2*n-5,-4,1),(-n-6,n-2,1),(-n-1,2*n,1),(-1,2*n,1),(-n-3,-7,2),(n+2,-2*n-9,2),(2*n+7,n-4,3),(n+3,-2*n-10,4),(2*n+5,-5,4),(2*n+6,n-3,5),(-n-4,2*n-1,6),(2*n+3,2*n-1,6),(-2*n-4,-5,7)]:yield 4,x,y,d,1
    yield 4,n+2,n+2,0,k-1
    yield 4,2*n+4,-2*n-7,2,k
    yield 4,n+8,-6,3,k-1
    yield 4,-n-2,-n-5,4,k
    yield 4,n+1,n+3,6,k
    yield 4,-2*n-2,n-3,7,k-1
    yield 4,-n,2*n-1,7,k
    yield 4,0,-n-8,7,k+1
def patch(k):
    if k==3:
        return [tuple(map(int,line.split())) for line in Path(__file__).with_name("case3.txt").read_text().splitlines()]
    if k<3:raise ValueError("Expected k >= 3")
    return [(r,x+3*i*(d%2),y+3*i*(1-d%2),d) for r,x,y,d,c in scheme(k) for i in range(c)]
