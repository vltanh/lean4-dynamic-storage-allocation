"""Compare the public definitions and theorem statements with the Challenge."""

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "Palomar"
modules = ("Defs", "LimitDefs", "ScaleDefs", "AlphabetDefs", "FixedDefs",
           "AlignedDefs", "AlignedGameDefs", "MixedDefs", "FixedExceptionDefs", "RegionalDefs")


def shared(name):
    text = (ROOT / "ThreeSize" / (name + ".lean")).read_text()
    return text.split("-- BEGIN SHARED DEFINITIONS\n")[1].split("-- END SHARED DEFINITIONS")[0]


def check(path, expected):
    if sys.argv[1:] == ["--write"]:
        path.write_text(expected)
    elif path.read_text() != expected:
        raise SystemExit(f"Check {path.name} against the library and Solution")


header = """module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Finset.Card

/-!
# Online allocation of contiguous blocks

A known budget bounds live volume including the arrival. Allocations are
immediate, blocks never move and future releases are unknown. The reachable
boards of any winning strategy form a safe family, and selecting a witness
per insertion gives a strategy. Width counts payload positions.

For lengths 1, 2 and 3 the limiting ratio lies between 7/4 and 295/164.
This refutes Baeza-Yates's conjectured equality at 11/6. Geometrically
spaced copies give an unbounded additive gap in the predicted factor.
Fixed lists require every free listed choice to work.
Global alignment costs 23/12 even for adaptive play.

The regional upper bound is unconditional. Only regionalMinimum uses
external finite exclusions, stated explicitly as localBound and splitBound.
-/

@[expose] public section

"""
solution = (PALOMAR / "Solution.lean").read_text()
statements = solution[solution.index("open ThreeSize Filter"):]
statements = re.sub(r" :=\n  .*?(?=\n\n)", " := by sorry", statements, flags=re.S)
check(PALOMAR / "Challenge.lean", header + "\n".join(map(shared, modules)) + "\n" + statements)
names = ["Allocation." + t for t in re.findall(r"^theorem (\w+)", solution, re.M)]
config = {
    "challenge_module": "Palomar.Challenge",
    "solution_module": "Palomar.Solution",
    "theorem_names": names,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
check(PALOMAR / "comparator.json", json.dumps(config, indent=2) + "\n")

audit = ROOT / "scripts" / "Audit.lean"
paths = [ROOT / "ThreeSize.lean", PALOMAR / "Solution.lean", *(ROOT / "ThreeSize").rglob("*.lean")]
imports = sorted("import all " + ".".join(p.relative_to(ROOT).with_suffix("").parts) for p in paths)
check(audit, re.sub(r"(?m)^(?:import all .+\n)+", "\n".join(imports) + "\n", audit.read_text()))

if sys.argv[1:] != ["--write"]:
    metadata = (PALOMAR / "formalization.yaml").read_text()
    if re.findall(r"^      lean: (\S+)$", metadata, re.M) != names:
        raise SystemExit("Check the theorem alignment in formalization.yaml")
