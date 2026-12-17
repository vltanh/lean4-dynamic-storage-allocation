#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py
python3 periods.py
python3 test.py
python3 demo.py
(cd ../hand_proof && python3 verify_masks.py)
