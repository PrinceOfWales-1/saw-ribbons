# The case for exactly four layers around saw ribbons

Owain Dutfield · Working draft · 15 December 2026

> **Status:** the finite cases have been checked by computer. The argument for every length is written up but hasn’t been independently confirmed or peer reviewed. See the [research record](RESEARCH.md).

I think the limit is **exactly four layers** for every saw ribbon in this family, however many teeth you add. The draft gives a way to build four complete layers on the square grid and an argument that no arrangement can fit a fifth.

<picture>
  <source media="(max-width: 640px)" srcset="./figures/ribbons-stacked.svg">
  <img src="./figures/ribbons.svg" width="100%" alt="Two saw ribbons drawn to the same scale. The three-tooth ribbon has 31 squares. One extra tooth brings the four-tooth ribbon to 40 squares.">
</picture>

Each blue block adds one tooth and nine squares. The four orange squares at the end stay the same.

To build the first layer, surround a ribbon completely with copies of itself. You can rotate or flip the copies, but they must stay on the grid and cannot overlap. For the next layer, surround the whole patch.

[Anton Bakker’s Heesch Number Atlas](https://heesch-atlas.netlify.app/census) lists both ribbons, $W(3,3)$ and $W(3,4)$, as well as the five-tooth example. The draft considers the whole family $W(3,k)$ for every integer $k \ge 3$.

## Yeah, have a look at this.

[![The 1,003-square saw ribbon with 111 teeth, its four layers and a close-up of the centre tile’s tip.](twenty-ribbons/1003-squares.png)](twenty-ribbons/1003-squares.png)

That’s **1,366 copies** of the same ribbon, centre included. Count every little square and you get **1,370,098**. [See the tile](twenty-ribbons/examples/111-cells.tsv) or [check where every copy goes](twenty-ribbons/examples/111-patch.tsv).

## Check the maths

[Explore twenty larger examples](twenty-ribbons/README.md) from 832 to 1,003 squares. Each comes with its cell coordinates and a complete four-layer arrangement. You can [rerun the finite checks](twenty-ribbons/check.cpp) for each size.

[Read the draft](four-coronas.pdf) · [Try the checks](src/anc/README.txt) · [Download the files](https://github.com/PrinceOfWales-1/saw-ribbons/releases)

This draft hasn’t been peer reviewed. I’d particularly welcome a second look at how the finite checks extend to ribbons of any length. If you spot a gap or know of earlier work, I’d be glad to hear from you.

## Contributors

- **Owain Dutfield** directed the search towards larger square-grid tiles, proposed testing a sample of shapes at each size and suggested varying the repeating section of the ribbon.
- **OpenAI Codex** (AI assistant) developed the four-layer construction for the family and the argument ruling out a fifth layer on the grid. It wrote the search and verification programs, formalised parts of the argument in Lean, analysed the results and drafted the manuscript and figures.

Section 8 of the [draft](four-coronas.pdf) describes these contributions.

## Citing and reusing this work

Use the details in [CITATION.cff](CITATION.cff), or GitHub’s “Cite this repository” button. Code is under the MIT License, and the draft, figures and data are under CC BY 4.0. See [licensing](LICENSING.md).

<details>
<summary>Verification and build instructions</summary>

The [verification notes](src/anc/README.txt) cover the Python programs and the parts formalised in Lean. To build the PDF, run `pdflatex -no-shell-escape main.tex` twice in [src](src).

For background, see [Craig Kaplan’s work on Heesch numbers of unmarked polyforms](https://arxiv.org/abs/2105.09438).

</details>
