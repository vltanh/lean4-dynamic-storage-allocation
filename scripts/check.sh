#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'if not __debug__: raise SystemExit("Verification requires Python assertions")'
sha256sum --quiet --check scripts/SHA256SUMS
python3 scripts/check_sync.py
cmp ThreeSize/Plans.lean <(python3 scripts/plans.py)
cmp ThreeSize/RoundingData.lean <(python3 scripts/rounding.py)
python3 scripts/cell_tries.py
python3 scripts/test_regional_allocator.py
