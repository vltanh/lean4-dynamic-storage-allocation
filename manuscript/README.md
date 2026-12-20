# Manuscript sources

The [main paper](../papers/three_sizes.pdf) uses the AMS article class (`amsart`). Its main results can be checked on paper. The [companion](../papers/supporting_results.pdf) presents sharper computer-assisted bounds and the full systems evaluation. The earlier [short hand proof](../papers/by_hand.pdf) is self-contained and shares sources with the main manuscript.

## Build

Use pdfLaTeX with AMS classes, AMS fonts, Latin Modern, booktabs, graphicx, xcolor, microtype and hyperref. The companion and shorter proof also use geometry and fancyhdr. The main paper uses [bibliography.tex](bibliography.tex) and the companion uses [references.tex](references.tex). No BibTeX pass is needed. The manuscript is an unsigned draft. From this directory run

```sh
mkdir -p build
for paper in three_sizes supporting_results by_hand
do
  latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build "$paper.tex"
done
```

Alternatively, run `pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build three_sizes.tex` three times for the main paper and substitute the other filenames to build the remaining documents. Check the PDF and log before replacing any copy under `../papers/` and refresh its entry in `../SHA256SUMS`. TeX distribution versions can affect the PDF bytes.

## Main paper

- [three_sizes.tex](three_sizes.tex) sets out the model, main theorem and proof dependencies.
- Section 2 in [context.tex](context.tex) reviews prior work, derives the comparison interval under the same rules and relates the peak to the offline optimum.
- Section 3 and Appendix A use [staged.tex](staged.tex), [lookup.tex](lookup.tex) and [tables.tex](tables.tex) for the survivor argument and pair planner.
- Sections 4–6 use [profiles.tex](profiles.tex), [cell.tex](cell.tex) and [compose.tex](compose.tex) to derive the minimum cell width, prove its insertion rules and handle all finite budgets.
- Section 7 and Appendix B use [choices.tex](choices.tex) and [static.tex](static.tex) for the fixed-list optimum, the tradeoff with a limited number of cells and the bound on exceptional options.
- [outlook.tex](outlook.tex) separates the computational results and measurements in Section 8 from the six open questions in Section 9.

## Companion and short proof

[The companion driver](supporting_results.tex) collects the [successive-refill certificates](refills.tex), [threshold constructions](regions.tex), [experiments](evaluation.tex), [extensions](extensions.tex) and [verification protocol](verification.tex). Only optimality for independent regions of width at most 23 needs the additional exclusion search.

[The short proof](by_hand.tex) gives the staged and compact results alone. Its build requires no measurement tables or solver output.

## Optional checks

With Python 3.10 or later, run the following from this directory.

```sh
python3 check_tables.py
python3 extract.py --check
```

The first script compares the printed survivor and planner data, recomputes splice maxima and checks Appendix B against the fixed-list witnesses. The second compares the timing tables with [archived samples](../systems/results/measurements.json). Run `python3 extract.py` to regenerate the tables without rerunning timings. The [verification guide](../docs/verification.md) explains the full repository checks.
