"""Regenerate printed numbers from the archived experiments, without retiming."""
import argparse
import json
from pathlib import Path
from statistics import median, quantiles

here = Path(__file__).resolve().parent
data = json.loads((here.parent.parent / "systems/results/measurements.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="fail on stale tables without rewriting them")
args = parser.parse_args()


def emit(filename, rows):
    table = here / filename
    text = "\n".join(rows) + "\n"
    if args.check:
        if table.read_text() != text:
            raise SystemExit(f"{filename} differs from the archived results")
        print(f"{filename} matches the archived results.")
    else:
        table.write_text(text)


names = {"holes": r"Proposition~\ref{prop:ff}", "fifo": "FIFO",
         "mixed": "Random", "table": "SQL Table", "cache": "SQL Cache"}
rows = []
for name, a in data["replay"].items():
    row = [names[name.split("-")[0]]]
    row += [f"{a[k]:,}" for k in ("peak", "ff", "reserve")]
    for key in ("scan", "indexed", "pool"):
        times = a["total_ns"][key]
        assert len(times) == 15
        row.append(f"{median(times)/(a['rounds']*a['events']):.1f}")
    rows.append(" & ".join(row) + r"\\")
emit("figures/timings.tex", rows)

rows = []
for name in ("table", "cache"):
    r = data["sqlite"][name]
    row = [name.title(), f"{data['replay'][name]['events']//2:,}"]
    for key in ("stock", "pool"):
        values = r["total_ns"][key]
        assert len(values) == 15
        lo, med, hi = quantiles([x/(1e6*r["runs_per_sample"]) for x in values], n=4)
        row.append(f"{med:.2f} [{lo:.2f}, {hi:.2f}]")
    rows.append(" & ".join(row) + r"\\")
emit("figures/sqlite.tex", rows)
