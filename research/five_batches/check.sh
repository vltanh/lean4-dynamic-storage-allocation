#!/usr/bin/env bash
set -eu -o pipefail
cd "$(dirname "$0")"
python3 check_upper.py
python3 allocator.py
python3 check_g.py
g++ -O3 -std=c++17 check_k.cpp -o check_k
(cat input.dat; gzip -dc k.gz) | ./check_k
python3 arithmetic.py
python3 balance.py
