# Twenty long saw ribbons

How do 1,003 squares fit into a ribbon only four squares high? Start with the four fixed squares and repeat a nine-square block 111 times. The image shows the whole ribbon in red, then one arrangement of four layers and a close-up of the tip.

![A 1,003-square saw ribbon, all 1,366 copies in its patch, and a magnified view of how the teeth fit together.](1003-squares.png)

For each of these twenty sizes, the [C++17 checker](check.cpp) verifies a four-layer arrangement and checks an elimination certificate for the upper bound. The argument that the certificate rules out every fifth layer is in Section 4 of the [working draft](../four-coronas.pdf). These tests concern square-grid placements with rotations and reflections allowed. The argument for arbitrary lengths is separate.

## Reproduce the checks

From this directory, run

```sh
c++ -std=c++17 -O2 check.cpp -o check
./check
```

Compare the output with [results.csv](results.csv). To run just the 1,003-square example, use `./check 111 111`. The last two columns give the lower and upper bounds. See the [technical notes](README.txt) for Windows commands, the contact tests and the meaning of each count.

The checker generates its own placements from [placements.tsv](placements.tsv) and reads the upper-bound rules from [rules.json](rules.json). Both data files come from the [draft’s ancillary material](../src/anc/). The tables below give the expanded coordinates for drawing or independent tests. You can check the files against [SHA256SUMS.txt](SHA256SUMS.txt).

## Coordinates and placements

Each cell is a unit square at integer coordinates. In a patch row `layer, x, y, d`, start with the listed cells. If `d ≥ 4`, negate their second coordinate. Apply the rotation `(u, v) → (−v, u)` exactly `d mod 4` times, then add `(x, y)`. The image takes increasing y downwards. Layer zero is the centre and is included in the copy count.

| Teeth | Squares | Copies | Tile | Four layers |
| ---: | ---: | ---: | --- | --- |
| 92 | 832 | 1,138 | [Cells](examples/92-cells.tsv) | [Placements](examples/92-patch.tsv) |
| 93 | 841 | 1,150 | [Cells](examples/93-cells.tsv) | [Placements](examples/93-patch.tsv) |
| 94 | 850 | 1,162 | [Cells](examples/94-cells.tsv) | [Placements](examples/94-patch.tsv) |
| 95 | 859 | 1,174 | [Cells](examples/95-cells.tsv) | [Placements](examples/95-patch.tsv) |
| 96 | 868 | 1,186 | [Cells](examples/96-cells.tsv) | [Placements](examples/96-patch.tsv) |
| 97 | 877 | 1,198 | [Cells](examples/97-cells.tsv) | [Placements](examples/97-patch.tsv) |
| 98 | 886 | 1,210 | [Cells](examples/98-cells.tsv) | [Placements](examples/98-patch.tsv) |
| 99 | 895 | 1,222 | [Cells](examples/99-cells.tsv) | [Placements](examples/99-patch.tsv) |
| 100 | 904 | 1,234 | [Cells](examples/100-cells.tsv) | [Placements](examples/100-patch.tsv) |
| 101 | 913 | 1,246 | [Cells](examples/101-cells.tsv) | [Placements](examples/101-patch.tsv) |
| 102 | 922 | 1,258 | [Cells](examples/102-cells.tsv) | [Placements](examples/102-patch.tsv) |
| 103 | 931 | 1,270 | [Cells](examples/103-cells.tsv) | [Placements](examples/103-patch.tsv) |
| 104 | 940 | 1,282 | [Cells](examples/104-cells.tsv) | [Placements](examples/104-patch.tsv) |
| 105 | 949 | 1,294 | [Cells](examples/105-cells.tsv) | [Placements](examples/105-patch.tsv) |
| 106 | 958 | 1,306 | [Cells](examples/106-cells.tsv) | [Placements](examples/106-patch.tsv) |
| 107 | 967 | 1,318 | [Cells](examples/107-cells.tsv) | [Placements](examples/107-patch.tsv) |
| 108 | 976 | 1,330 | [Cells](examples/108-cells.tsv) | [Placements](examples/108-patch.tsv) |
| 109 | 985 | 1,342 | [Cells](examples/109-cells.tsv) | [Placements](examples/109-patch.tsv) |
| 110 | 994 | 1,354 | [Cells](examples/110-cells.tsv) | [Placements](examples/110-patch.tsv) |
| 111 | 1,003 | 1,366 | [Cells](examples/111-cells.tsv) | [Placements](examples/111-patch.tsv) |

[Anton Bakker’s Heesch Number Atlas](https://heesch-atlas.netlify.app/census) records earlier examples of this family. OpenAI Codex wrote the checker and generated the data and figure. We welcome independent checks.
