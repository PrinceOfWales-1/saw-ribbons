Grid Heesch number four for saw ribbons
Ancillary certificate files

Use Python 3.11 or newer. The finite checks need only the Python standard
library. Work inside this folder. Do not suppress assertions. Run

    python audit_rows.py
    python lower.py
    python boxes.py
    python upper.py
    python reduction.py
    python notch.py
    python wider.py

Any failed assertion or nonzero exit requires investigation. The
programs read local data only. For example, the final lines should be

    lower.py    42 538 205516
    upper.py    64 580 8108 2028886 OK
    wider.py    91 91 864 23207 OK

Symbolic checks (Sections 3 and 6, Appendix C)
---------------------------------------------
lower.py calls audit_rows.py before expanding any placements. It compares
the expansions against the coefficient table. At every stage it tests
edge connectivity by a graph traversal, rules out diagonal pinches and
checks the Euler count. boxes.py uses the same audited coefficients in a
separate calculation with affine intervals. It works with all k >= 40
at once. The output counts 3317 elementary rectangles in the union of
the shifted grids. Each of the five Euler polynomials has coefficients
[0, 0, 1] in descending order. The separate k = 3 layout and all k up
to 42 still undergo the direct lower.py tests.

reduction.py reads rules.json directly. It compiles the geometric
predicates, including the two rule indices and rank skips, to the
comparison language of Lemma 4. The same comparisons are used to test
for failures at 64. For the list test the indices are unbounded and
the box preimages are finite. For individual rules and pairs the
indices range from 0 to 58 at 64. The expected summary includes

    8 orientations x 9 residue classes: 8108 unique contacts
    Rule pairs after fixed skips: 735666
    Eligible index pairs at 64 : 2028886
    Distinct atoms: 273 maximum |B|: 7

Run python reduction.py --atoms to print each distinct comparison once.
An output row p q A B denotes p - q <= A*k + B. The vertex names are
0, i, j. See Appendix C for the mapping from the certificate conditions
to the tests. The check uses Python integer arithmetic. The proof that
these Boolean tests transfer to every k >= 64 is Lemma 4.

The programs and written arguments are part of the proof. The Lean
files check selected general results and do not certify the Python
programs or the data. There is no off-grid conclusion.

Data files
----------
construction.py contains the affine placement list for k >= 4.
case3.txt is the exceptional 72-copy layout for k = 3. Each line gives
the layer, x, y and orientation as defined in Section 2. Coordinates are
cell indices. A positive y coordinate goes down in the illustrations.
lower.py checks both types of construction through k = 42.

small.txt contains levels and ranks for k from 3 through 17. Each line
gives k, orientation, x, y, level, rank, witness x and witness y.
rules.json contains the 17-field rules of Section 5. The last two
coordinates of an expanded rule are ignored for reversal entries.
upper.py constructs geometric contacts independently of the rule data
and checks Sections 4 and 5 from k = 3 through 64. The upper checker
counts ordered pairs that survive the eligibility skips in condition 2.

wider.json gives explicit patches keyed by tile area, with the case3
placement convention. widths.txt uses the small.txt format with area
as the first field. wider.py passes the four wider examples to the two
checkers. Its first line per example gives width, k, area, copies and
patch area. The next line repeats the area as case identifier and tile
area, followed by the contact and pair counts and OK.

Appendix A
----------
Run python notch.py in this directory for an additional finite check of
the table in Appendix A. For 3 <= k <= 64 it enumerates placements over
the specified cell, tests disjointness from the centre, and compares the
list to the table and the certificate labels. In the output the first
two columns are k and the number of legal placements. The last five
columns count them by certificate level. At k = 4 the line should read

    4 24 13 6 0 5 0


Appendix B and the symbolic check
----------------------------------
Run python audit_rows.py with assertions enabled. Its last line should be
All 54 coefficient rows match the source. No finite interpolation used.

For a row of placements.tsv with fields r Ax Bx Ay By d Ac Bc, use
x=Ax*k+Bx, y=Ay*k+By and c=Ac*k+Bc. In the paper's table n=3*k.
The script reads the source of scheme(k), uses coefficient arithmetic
and compares the resulting list with the table. The finite geometric
checks in lower.py are a separate step. The second table of Appendix B
lists case3.txt in row order, six copies per printed line.

Lean proofs
-----------
The subdirectory lean contains proofs for particular statements. Lean
4.37.0 and its standard library are required only for this part. The
lean-toolchain file specifies the version. With that toolchain installed
and lean on PATH, run these commands inside the lean subdirectory.

    lean Transfer.lean
    lean Elimination.lean

Alternatively run python replay.py there. This also checks the compiler
version and screens the eight printed axiom reports for dependencies
outside propext, Classical.choice and Quot.sound.

Statement map, with declarations in namespace Ribbon or Ribbon.Grid

    endpointOrder        Section 3, stability of endpoint order
    eulerQuadratic       Section 3, the quadratic interpolation step
    noFive               Lemma 3, elimination given a valid certificate
    noFiveRibbon         Conditional application to the specified grid
    differenceCutoff     Lemma 4, the abstract comparison language
    notchClassification  Appendix A, necessity and sufficiency of the table
    notchCount           Appendix A, bijection with 4k+8 indices
    forcedSlot           Appendix A, covering the cell in a five-layer patch

Elimination.lean uses rank zero for the reversal entries marked -1 in
the paper. In the grid definition, swap exchanges the axes and sx, sy
negate the respective local coordinates if true. Formulae for the
placement of the centre use the identity motion. All figures use grid
coordinates increasing down the page.

The Lean files do not certify the supplied Python data or the full
reduction from geometric predicates to the comparison language. The
geometric arguments and finite checks are essential to Theorem 1.
