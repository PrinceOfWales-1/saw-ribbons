# Research record

Last updated 17 December 2026.

I’m Owain Dutfield, the author of this project.

## How this started

I was looking through the Heesch number 4 examples in [Anton Bakker’s Heesch Number Atlas](https://heesch-atlas.netlify.app/census) and noticed that the largest square-grid ones seemed to follow the same pattern. I wondered whether it would keep working for much larger tiles, so I directed an AI-assisted search to find out. It did for every size we checked, up to 1,003 squares, and that led to the draft argument for every length.

## What the AI did

I used OpenAI Codex throughout. It developed the general four-layer construction and the argument against a fifth layer, wrote the code and Lean proofs, and drafted the manuscript and figures. Section 8 of the [draft](four-coronas.pdf) describes these contributions.

## What was already known

$W(3,3)$, $W(3,4)$ and $W(3,5)$ come from Anton Bakker’s programme and were already listed in the atlas. My question was whether the pattern continued.

## What is being studied

Cells are unit squares with integer coordinates. Let b(x) = 1 when x leaves remainder 2 on division by 3, and b(x) = 0 otherwise. For an integer k ≥ 3, the saw ribbon W(3,k), called R_k in the draft, consists of:

- every cell (x, y) with 0 ≤ x ≤ 3k and b(x) ≤ y ≤ b(x) + 2
- the single cell (3k + 1, 0).

It has 9k + 4 cells. Copies may be translated, rotated and reflected, but must stay on the grid and must not overlap.

A *corona* is a layer of copies that completely surrounds the patch so far, including at corners. The *grid Heesch number* is the largest number of coronas that can be built one after another. Section 2 of the draft gives the precise definition and its conventions on holes.

## Status

| Claim | Support so far |
| --- | --- |
| Four layers exist for 3 ≤ k ≤ 42, and for 92 ≤ k ≤ 111 | Checked by computer |
| No fifth layer for 3 ≤ k ≤ 64, and for 92 ≤ k ≤ 111 | Elimination certificate checked by computer, combined with the written argument in Section 4 |
| Exactly four layers for every k ≥ 3 | Written argument in Sections 3 to 6, supported by the finite checks |
| Selected lemmas | Formalised in Lean. This does not cover the whole argument |
| Placements off the grid | Not studied |
| Novelty | Not established. No claim of priority is made |

The manuscript is written in theorem and proof form, but it is a working draft. It has not been peer reviewed, and the general argument should be treated as unconfirmed until it has been checked independently.

## Chronology

These dates come from this repository's commits and releases, in UTC.

| Date | Milestone |
| --- | --- |
| 15 December 2026 | First public draft, construction, certificates and checking programs, released as [v0.1.1](https://github.com/PrinceOfWales-1/saw-ribbons/releases/tag/v0.1.1) without a byline |
| 15 December 2026 | [v0.1.2](https://github.com/PrinceOfWales-1/saw-ribbons/releases/tag/v0.1.2) restored the author's name, with the mathematics unchanged |
| 15 December 2026 | Twenty larger examples, k = 92 to 111, and a C++ checker added ([65f2363](https://github.com/PrinceOfWales-1/saw-ribbons/commit/65f2363)) |
| 16 December 2026 | Contributions described in the README ([01ef388](https://github.com/PrinceOfWales-1/saw-ribbons/commit/01ef388)) |
| 17 December 2026 | Licences, citation details and this record added in [v0.1.3](https://github.com/PrinceOfWales-1/saw-ribbons/releases/tag/v0.1.3). [v0.1.4](https://github.com/PrinceOfWales-1/saw-ribbons/releases/tag/v0.1.4) added the account of how the project started, here and in Section 8 of the draft |
