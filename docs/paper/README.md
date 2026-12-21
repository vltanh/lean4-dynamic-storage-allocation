# Manuscripts

[Online storage allocation with three block sizes](main.pdf) develops the game, the counterexample and the exact widths. [Successive refills and threshold policies](supporting_results.pdf) gives the external lower-bound certificates, regional search and systems evaluation. The [short hand proof](by_hand.pdf) treats ordered stages and the compact allocator.

## Build

Use pdfLaTeX with AMS classes and fonts, Latin Modern, booktabs, graphicx, xcolor, microtype, hyperref, geometry and fancyhdr. The bibliographies are part of the sources. Run from this directory.

```sh
mkdir -p build
for paper in main supporting_results by_hand
do
  latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build "$paper.tex"
done
```

Without latexmk, run `pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex` until references settle. Substitute the other filenames as needed. The [checksum manifest](../../scripts/SHA256SUMS) covers the distributed PDFs. TeX distribution versions can affect the PDF bytes.

## Reading the source

| Main paper | Content |
| --- | --- |
| [Introduction](main.tex), [prior work](sections/context.tex) | Model, benchmark bounds, equality conjecture and failure of the aligned construction |
| [Ordered stages](sections/staged.tex), [lookup](sections/lookup.tex), [Appendix A](appendices/tables.tex) | Survivor choices and reusable pair plans |
| [Profiles](sections/profiles.tex), [cell](sections/cell.tex), [composition](sections/compose.tex) | Cell width, placement rules and the compact upper bound |
| [Choices](sections/choices.tex), [Appendix B](appendices/static.tex) | Fixed lists, tradeoff and exceptional options |
| [Further bounds](sections/outlook.tex), [exact widths](sections/sharp.tex) | Refill bounds, experiments, geometric examples, alignment, finite rounding, regional optimality and open questions |

The [companion](supporting_results.tex) covers [successive refills](sections/refills.tex), [regional policies](sections/regions.tex), [experiments](sections/evaluation.tex), [extensions](appendices/extensions.tex) and [reproduction](appendices/verification.tex). The [short proof](by_hand.tex) shares its mathematical sections with the main paper.

## Table checks

With Python 3.10 or later run

```sh
python3 check_tables.py
python3 extract.py --check
```

The checks compare the printed survivor and pair data, splice maxima, fixed-list witnesses and timing tables to the proof inputs and [archived samples](../../systems/results/measurements.json). See the [verification guide](../verification.md) for the wider replay.
