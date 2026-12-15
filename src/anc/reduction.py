"""Proposition 5. Compile the rule checks to Lemma 4 comparisons and
evaluate those comparisons at 64. No external packages or upper.py imports.
Use --atoms to print the distinct normalized comparisons as p q A B,
meaning p - q <= A*k + B, with p,q in {0,i,j}.
"""
import json
import sys
from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
from typing import NamedTuple

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
K = 64
N = K - 5                         # i,j = 0,...,K-6 for moving rules
atoms = set()

# Scalars are (a,u,v,b) for a*k + u*i + v*j + b. Points are pairs.
def line(a=0, b=0):
    return (a, 0, 0, b)

Z, I, J = line(), (0, 1, 0, 0), (0, 0, 1, 0)

def neg(x):
    return tuple(-t for t in x)

def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))

def minus(x, y):
    return add(x, neg(y))

def diff(p, q):
    return minus(p[0], q[0]), minus(p[1], q[1])

def at_j(p):
    return tuple((a, 0, u, b) for a, u, v, b in p)

def move(d, point, flip=neg):
    x, y = point
    if d >= 4:
        y = flip(y)
    for _ in range(d % 4):
        x, y = flip(y), x
    return x, y

def inv(d):
    return d if d >= 4 else (-d) % 4

def relative(d, e):
    # Q^r F^s has F Q = Q^(-1) F.
    return ((e-d if d < 4 else d-e) % 4) + 4*((d >= 4) != (e >= 4))

# Single entry point for normalization. Encode x <= y (or x < y).
names = {(0, 0): ("0", "0"), (1, 0): ("i", "0"), (-1, 0): ("0", "i"),
         (0, 1): ("j", "0"), (0, -1): ("0", "j"),
         (1, -1): ("i", "j"), (-1, 1): ("j", "i")}

@cache
def le(x, y, scale=1, strict=False):
    a, u, v, b = minus(x, y)
    assert scale in (1, 3) and a % scale == u % scale == v % scale == 0
    atom = u//scale, v//scale, -a//scale, (-b-int(strict))//scale
    assert atom[:2] in names and abs(atom[3]) <= 16, (x, y, atom)
    atoms.add(atom)
    return atom

def bound(atom):
    return atom[2]*K + atom[3]

@cache
def bits(atom):
    # Bit N*i+j is the truth value of this comparison at (K,i,j).
    u, v, _, _ = atom
    rhs = bound(atom)
    row = sum(1 << j for j in range(N) if v*j <= rhs)
    if u == 0:
        return row * sum(1 << (N*i) for i in range(N))
    return sum(1 << (N*i+j) for i in range(N) for j in range(N)
               if u*i+v*j <= rhs)

def domain(index, moving):
    last = line(1, -6) if moving else Z
    return bits(le(Z, index)) & bits(le(index, last))

# Boxes are pairs of inclusive intervals of step three. All endpoints
# have fixed residue, and every interval used is nonempty for all k >= K.
def opposite(interval):
    lo, hi = interval
    return neg(hi), neg(lo)

def sum_box(P, Q):
    return tuple((add(l, a), add(h, b)) for (l, h), (a, b) in zip(P, Q, strict=True))

def singleton(x, y):
    return ((x, x), (y, y))

def grow(boxes):
    shifts = [singleton(line(0, x), line(0, y)) for x, y in product(range(-1, 2), repeat=2)]
    return {sum_box(p, q) for p in boxes for q in shifts}

def tile():
    for a, t in product(range(3), repeat=2):
        b = t + int(a == 2)
        end = a if a == 0 or (a, b) == (1, 0) else a-3
        yield ((line(0, a), line(3, end)), (line(0, b), line(0, b)))

def residue(x):
    a, u, v, b = x
    assert a % 3 == u % 3 == v % 3 == 0
    return b % 3

def group(boxes, limit):
    # Boxes in one group form a union. Reject unsupported endpoints.
    out = defaultdict(list)
    for box in boxes:
        for lo, hi in box:
            a, u, v, b = minus(hi, lo)
            assert lo[1:3] == hi[1:3] == (0, 0)
            assert residue(lo) == residue(hi) and a >= 0 and a*K+b >= 0
            assert max(abs(lo[3]), abs(hi[3])) <= limit
        out[residue(box[0][0]), residue(box[1][0])].append(box)
    return out

@cache
def interval_test(x, interval):
    lo, hi = interval
    assert residue(x) == residue(lo) == residue(hi)
    return le(lo, x, 3), le(x, hi, 3)

@cache
def interval_bits(x, interval):
    left, right = interval_test(x, interval)
    return bits(left) & bits(right)

# An unbounded translation (3i+alpha,3j+beta) has a *finite* preimage
# in any given box. Decode its two normalized bounds per axis at K.
def indices(x, interval, unit):
    left, right = interval_test(x, interval)
    assert right[:2] == unit and left[:2] == tuple(-a for a in unit)
    return range(-bound(left), bound(right)+1)

def points(boxes, alpha, beta, unique=False):
    x, y = (0, 3, 0, alpha), (0, 0, 3, beta)
    result = set()
    for X, Y in boxes[alpha, beta]:
        for p in product(indices(x, X, (1, 0)), indices(y, Y, (0, 1))):
            if unique:
                assert p not in result, ("duplicate", alpha, beta, p)
            result.add(p)
    return result

# Membership for rule indices, including the case of an empty union.
regions = {}

@cache
def inside(point, key):
    x, y = point
    result = 0
    for X, Y in regions[key][residue(x), residue(y)]:
        # Do not short-circuit either axis or skip any box on the basis
        # of a truth value at K. Other lengths can give different masks.
        result |= interval_bits(x, X) & interval_bits(y, Y)
    return result

class Row(NamedTuple):
    d: int
    level: int
    positive: bool
    moving: bool
    t: tuple
    rank: tuple
    witness: tuple
    box: tuple

def read(row):
    assert len(row) == 17 and all(type(h) is int for h in row)
    d, a, b, e, c, f, g, L, u, v, w, p, q, r, m, n, o = row
    assert 0 <= d < 8 and 1 <= L <= 5
    assert (e, g) in ((0, 0), (1, 0), (0, 1))
    assert -7 <= b <= 10 and -7 <= f <= 10
    assert (not e or b >= 8) and (not g or f >= 8)
    assert ((u, v, w) == (0, 0, -1) or
            (u in (0, 1) and v in (0, 1) and 1 <= w <= 8))
    assert p % 3 == m % 3 == 0 and q in (0, 3) and n in (0, 3)
    assert abs(r) <= 13 and abs(o) <= 13
    t = ((3*a, 3*e, 0, b), (3*c, 3*g, 0, f))
    def span(x):
        h, z, _, b0 = x
        return line(h, b0), line(h+z, b0-6*z)
    return Row(d, L, w > 0, bool(e+g), t, (u, v, 0, w),
               ((p, q, 0, r), (m, n, 0, o)), tuple(map(span, t)))

def geometry(rows):
    T = set(tile())
    regions["tile"] = group(T, 7)
    regions["near"] = group(grow(T), 7)
    regions["zero"] = group([singleton(Z, Z)], 0)
    count = 0
    for d in range(8):
        # T - D_d T, and its dilation. Test all nine residue classes.
        overlap = {sum_box(P, move((d+2) % 4 + 4*(d >= 4), Q, opposite))
                   for P in T for Q in T}
        bad = regions["overlap", d] = group(overlap, 7)
        near = group(grow(overlap), 7)
        oriented = [r for r in rows if r.d == d]
        listed = group([r.box for r in oriented], 10)
        for a, b in product(range(3), repeat=2):
            actual = points(near, a, b) - points(bad, a, b)
            assert actual == points(listed, a, b, unique=True), (d, a, b)
            count += len(actual)
        for L in range(1, 6):
            regions["earlier", d, L] = group(
                [r.box for r in oriented if r.level < L], 10)
            regions["positive", d, L] = group(
                [r.box for r in oriented if r.level == L and r.positive], 10)
    return count

def pairs(rows):
    # Only fixed orientation, level and rank sign control branching.
    # In particular a vacuous implication at K still has both sides compiled.
    domains = {(a, b): domain(I, a) & domain(J, b)
               for a, b in product((False, True), repeat=2)}
    second = [(B, at_j(B.t), at_j((B.rank,))[0]) for B in rows]
    templates = survivors = singles = 0
    for A in rows:
        L, d = A.level, inv(A.d)
        valid = domains[A.moving, False]
        singles += valid.bit_count()
        if not A.positive:
            assert L < 5
            inverse = move(d, diff((Z, Z), A.t))
            assert not (valid & ~inside(inverse, ("positive", d, L))), A
            continue
        halo = inside(A.witness, "near") & ~inside(A.witness, "tile")
        assert not (valid & ~halo), A
        for B, t, rank in second:
            if B.level < L:
                continue
            templates += 1
            eligible = domains[A.moving, B.moving]
            if B.level == L and B.positive:
                eligible &= ~bits(le(rank, A.rank, strict=True))
            local = move(inv(B.d), diff(A.witness, t))
            eligible &= inside(local, "tile")
            survivors += eligible.bit_count()
            z = relative(A.d, B.d)
            shift = move(d, diff(t, A.t))
            same = inside(shift, "zero") if z == 0 else 0
            allowed = inside(shift, ("overlap", z)) | inside(shift, ("earlier", z, L))
            failure = eligible & (same | ~allowed)
            assert not failure, (A, B, divmod(failure.bit_length()-1, N))
    return singles, templates, survivors

def main():
    data = json.loads(Path(__file__).with_name("rules.json").read_text("ascii"))
    rows = list(map(read, data))
    assert len(rows) == 916 and sum(r.moving for r in rows) == 124
    count = geometry(rows)
    print("8 orientations x 9 residue classes:", count, "unique contacts", flush=True)
    singles, templates, survivors = pairs(rows)
    assert singles == count == 8108 and survivors == 2028886
    print("Rule pairs after fixed skips:", templates)
    print("Eligible index pairs at", K, ":", survivors)
    print("Distinct atoms:", len(atoms), "maximum |B|:", max(abs(t[3]) for t in atoms))
    if "--atoms" in sys.argv:
        for u, v, a, b in sorted(atoms):
            print(*names[u, v], a, b)
    print("PASS: all comparisons fit Lemma 4 and no failure occurs at 64.")

if __name__ == "__main__":
    main()
