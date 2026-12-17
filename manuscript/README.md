# Online storage allocation with three block sizes

[Read the paper](../papers/three_sizes.pdf) or start with [three_sizes.tex](three_sizes.tex). The manuscript uses pdfLaTeX with Latin Modern, AMS packages, booktabs, geometry, xcolor, microtype, fancyhdr and hyperref. The bibliography is included in the source. The PDF links to the fixed revision of the underlying checkers and measurement data.

## Build

Run these commands from this directory with Python 3.10 or later and a TeX distribution.

```sh
python3 check_tables.py
python3 extract.py --check
mkdir -p build
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build three_sizes.tex
```

Alternatively, run `pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build three_sizes.tex` three times. Review `build/three_sizes.pdf` and the log for unresolved references. To replace the checked-in copy after reviewing it, copy the PDF into `../papers/` and refresh its entry in `../SHA256SUMS`. TeX distribution versions can affect the PDF bytes.

## Standalone hand proof

[by_hand.pdf](../papers/by_hand.pdf) can be read independently. [by_hand.tex](by_hand.tex) includes [cell.tex](cell.tex) for the three insertion arguments, [compose.tex](compose.tex) for all finite budgets, and the staged proof and tables shared with the manuscript. Build it with the same LaTeX command using by_hand.tex as the input. The proof has no dependency on Python, solver outputs, external data files or generated measurement tables.

## Evidence

- Sections 1 and 2 introduce the model and the sharp staged estimate. [staged.tex](staged.tex) and [tables.tex](tables.tex) contain the survivor and planner witnesses. [check_tables.py](check_tables.py) compares the printed data with the proof inputs, including an independent computation of the splice maxima.
- Sections 3 and 4 present the [successive-refill certificates](refills.tex) and [threshold constructions](regions.tex). Only the optimality result for small regions needs the additional exclusion search.
- Sections 5 and 6 report the [experiments and open questions](evaluation.tex). Run `python3 extract.py` to regenerate both measurement tables from the [archived samples](../systems/results/measurements.json). It does not rerun timings.
- [extensions.tex](extensions.tex) covers fixed starts and weighted markers. [verification.tex](verification.tex) maps the statements to the computational evidence.

Run `bash verify.sh` from the repository root to check the proof inputs and the implementation as well as the printed tables. The [verification guide](../docs/verification.md) explains the separate optional solver replays.
