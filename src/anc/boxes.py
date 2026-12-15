"""Lemma 2. Check the construction directly with affine endpoints for k >= 40.
Coordinates below are (slope, intercept). No cell enumeration at a chosen k.
"""
from collections import defaultdict
from itertools import product
from audit_rows import audit

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

def add(x, y):
    return x[0]+y[0], x[1]+y[1]

def sub(x, y):
    return x[0]-y[0], x[1]-y[1]

def triple(x):
    return 3*x[0], 3*x[1]

def check(x, limit):
    assert x[0] % 3 == 0 and abs(x[1]) <= limit
    # With 3*40 > 2*limit, lexicographic order equals numerical order
    # for every k >= 40, including equality. Python orders tuples this way.
    assert 3*40 > 2*limit

def pieces(row):
    r, a, b, h, f, d, u, v = row
    count = (u, v)
    for x, t in product(range(3), repeat=2):
        y = t + int(x == 2)
        length = (1, int(x == 0 or (x, y) == (1, 0)))
        # Signed permutation of (x+3*i,y), before shifting along j.
        if d >= 4:
            y = -y
        sign = 1
        if d % 4 >= 2:
            x, y, sign = -x, -y, -1
        if d % 2:
            along, across = (h, f+x), (a, b-y)
        else:
            along, across = (a, b+x), (h, f+y)
        end = add(along, triple(sub(length, (0, 1)))) if sign == 1 else \
              sub(along, triple(sub(length, (0, 1))))
        main = min(along, end), add(max(along, end), (0, 3))
        copies = across, add(across, triple(count))
        yield (copies, main) if d % 2 else (main, copies)

def length(interval):
    a, b = sub(interval[1], interval[0])
    assert a % 3 == b % 3 == 0 and a >= 0 and a*40+b > 0
    return a//3, b//3

def area(X, Y):
    a, b = length(X)
    c, d = length(Y)
    return a*c, a*d+b*c, b*d

def grid(table):
    groups = defaultdict(list)
    for n, row in enumerate(table):
        for (x, X), (y, Y) in pieces(row):
            for dx, dy in product(range(-1, 2), repeat=2):
                l, h = add(x, (0, dx)), add(X, (0, dx))
                b, t = add(y, (0, dy)), add(Y, (0, dy))
                for end in (l, h, b, t):
                    check(end, 30)
                assert l < h and b < t
                assert (h[1]-l[1]) % 3 == (t[1]-b[1]) % 3 == 0
                groups[l[1] % 3, b[1] % 3].append((l, h, b, t, dx, dy, n))
    return groups.values()

def partition(rectangles, table):
    xs = sorted({v for rec in rectangles for v in rec[0:2]})
    ys = sorted({v for rec in rectangles for v in rec[2:4]})
    # For each elementary rectangle record the earliest layer occupying
    # it at each shift, and which unshifted progression owns it, if any.
    cells = defaultdict(dict)
    for x, X, y, Y, dx, dy, n in rectangles:
        layer, _, _, _, _, d, _, _ = table[n]
        for i in range(xs.index(x), xs.index(X)):
            for j in range(ys.index(y), ys.index(Y)):
                cell = cells[i, j]
                if (dx, dy) == (0, 0):
                    assert "owner" not in cell, ("overlap", n, cell)
                    cell["owner"] = n, (x if d % 2 else y)
                cell[dx, dy] = min(layer, cell.get((dx, dy), 5))
    for (i, j), cell in cells.items():
        yield (xs[i], xs[i+1]), (ys[j], ys[j+1]), cell

def verify():
    table = audit(announce=False)
    assert table[0] == (0, 0, 0, 0, 0, 0, 0, 1)
    reach = [set() for _ in table]
    euler = [[0, 0, 0] for _ in range(5)]
    count = 0
    for rectangles in grid(table):
        for X, Y, cell in partition(rectangles, table):
            count += 1
            first = min(v for key, v in cell.items() if key != "owner")
            # At stage r+1 the patch must contain all nine shifts at r.
            assert cell.get((0, 0), 5) <= first+1
            if "owner" in cell:
                n, origin = cell["owner"]
                layer, _, _, _, _, d, _, _ = table[n]
                if first < layer:
                    axis = X if d % 2 else Y
                    interval = tuple(sub(e, origin) for e in axis)
                    for e in interval:
                        check(e, 44)
                        assert e[1] % 3 == 0
                    reach[n].add(interval)
            coefficients = area(X, Y)
            for r in range(5):
                A, R, B, D = (cell.get(shift, 5) <= r
                              for shift in ((0, 0), (1, 0), (0, 1), (1, 1)))
                assert not (A and D and not (R or B))
                assert not (R and B and not (A or D))
                weight = int(A or R or B or D) - int(A or R) - int(A or B) + int(A)
                for j, c in enumerate(coefficients):
                    euler[r][j] += weight*c
    for n, row in enumerate(table):
        if n == 0:
            continue
        last = triple(row[-2:])
        check(last, 44)
        end = (0, 0)
        for left, right in sorted(reach[n]):
            assert (0, 0) <= left <= end and left < right <= last, (n, left, right)
            end = max(end, right)
        assert end == last, ("missing contact", n, end, last)
    assert euler == [[0, 0, 1]]*5
    print("Elementary rectangles in the nine residue grids:", count)
    print("Euler coefficients in descending order:", euler)
    print("PASS: symbolic construction for k >= 40.")

if __name__ == "__main__":
    verify()
