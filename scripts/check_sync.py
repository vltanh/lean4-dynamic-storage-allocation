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

The known budget includes the arrival. Blocks never move, and future
releases are unknown. Reachable boards form a safe family. Selecting a
witness for each required insertion gives a strategy.

For lengths 1, 2 and 3 the limiting ratio lies between 7/4 and 295/164,
refuting Baeza-Yates's conjectured equality at 11/6. Geometrically
spaced copies give an unbounded additive gap. Global alignment costs
23/12 even for adaptive play. Fixed lists allow every free listed choice.

Only regionalMinimum uses the finite exclusions localBound and splitBound.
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
