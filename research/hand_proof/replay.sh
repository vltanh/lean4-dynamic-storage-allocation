#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 lower.py
python3 staged.py
python3 fixed.py
python3 arbitrary.py
python3 weighted.py --small
python3 weighted.py
python3 independent.py
python3 test.py
python3 verify_masks.py
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT
g++ -Wall -Wextra -pedantic -O2 -std=c++17 test.cpp -o "$tmpdir/allocator_test"
"$tmpdir/allocator_test"
echo 'All checks passed.'
