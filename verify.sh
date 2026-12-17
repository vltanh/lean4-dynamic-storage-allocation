#!/usr/bin/env bash
# Default checks validate the unrestricted estimates. Full regional search is opt-in.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [[ "$#" -gt 1 || ( "$#" = 1 && "$1" != "--regional" ) ]]; then
  echo "Usage: bash verify.sh [--regional]" >&2
  exit 2
fi
python3 -c 'import sys, numpy; assert sys.version_info >= (3,10); print("Python", sys.version.split()[0], "NumPy", numpy.__version__)'
python3 -c 'if not __debug__: raise SystemExit("Verification requires Python assertions")'
sha256sum --quiet --check SHA256SUMS
cmp research/four_batches/machine.py research/five_batches/machine.py
echo "Checking the staged game, fixed starts and weighted extension"
bash research/hand_proof/replay.sh
echo "Checking the manuscript tables against the proof inputs and timing samples"
python3 manuscript/check_tables.py
python3 manuscript/extract.py --check
echo "Checking the C pool, first-fit witnesses and archived SQLite traces"
bash systems/check.sh
echo "Checking the four-batch bound, periodic words and concrete adversary"
bash research/four_batches/replay.sh
echo "Checking the unrestricted bounds and the balancing identities"
bash research/five_batches/check.sh
(
  cd research/five_batches
  python3 staged.py
  if [[ "${1:-}" = "--regional" ]]; then
    python3 regional.py "${JOBS:-1}"
  else
    echo "Regional case coverage checked. Full safety games require --regional."
  fi
)
