Twenty long saw ribbons
Grid Heesch number tests for W(3,k) with 92 through 111 teeth

All 20 passed both checks. The 20 cases are examples from one family.
They do not by themselves establish the theorem for all lengths.

Read results.csv for per-shape numbers. The centre column is always 1.
Copies includes the centre. The pairs count includes every ordered contact
pair examined after the level and rank exclusions. These are local checks,
not counts of distinct global arrangements.

To draw a case, for example k=100, use examples/100-cells.tsv for a
single tile and examples/100-patch.tsv for its placement list. Each row
in the latter gives the layer, translation x,y and symmetry d. Reflect
the cell coordinates by negating y when d >= 4, rotate by (x,y) -> (-y,x)
a total of d mod 4 times, then translate. The diagrams take y downward.

Reproduce the finite checks in this directory with a C++17 compiler.
The executable reads placements.tsv and rules.json from this directory.

Linux or macOS
    c++ -std=c++17 -O2 check.cpp -o check
    ./check

Windows in the Visual Studio developer command prompt
    cl /std:c++17 /EHsc /O2 check.cpp
    check.exe

The optional first and last tooth counts can be passed as integers
between 18 and 120. For the default 92 to 111 run compare the output
with results.csv. The examples/ files are easy-to-draw expansions from
the paper. The checker regenerates the placements from the coefficients.
It exits on the first failed condition.

Four layers
The checker generates each tile from scratch, expands the 54 rows, and
tests disjointness, contact and full eight-neighbour halo coverage. For
each cumulative patch it traverses the occupied cells by shared edges,
excludes diagonal pinches, and counts vertices, edges and cells to verify
Euler characteristic one. This tests connectivity, no holes and disc
boundaries. It uses no fuzzy geometry.

No fifth layer
The checker enumerates the translations of all eight symmetries with
cell differences, separately recording overlaps and direct contacts. It
checks the supplied rules give each legal contact exactly one entry. It
then checks every positive witness, reversal and candidate covering tile.
The argument that this excludes every possible fifth layer is the
elimination lemma in Section 4 of the paper. Failure to extend a single
drawing would not give this upper bound. The test uses the draft's data
and that lemma, with a separate implementation of the finite tests.
Only grid placements are covered. Reflections are allowed.

The 20 tests covered 25,040 copies, 23,046,020 occupied cells, 255,160
directed contacts and 100,885,260 ordered pair checks in total. The
published Python checker reproduced the upper counts at 92, 100 and 111.

Source of the placement and certificate data
https://github.com/PrinceOfWales-1/saw-ribbons/releases/tag/v0.1.2
Earlier examples can be found in Anton Bakker's Heesch Number Atlas
https://heesch-atlas.netlify.app/census
