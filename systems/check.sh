#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 generate.py > "$tmp/current.inc"
cmp policy.inc "$tmp/current.inc"
flags=(-std=c11 -Wall -Wextra -Werror -pedantic -O2)
if [[ "${SANITIZE:-0}" == 1 ]]; then
    flags+=(-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=all -no-pie)
fi
"${CC:-cc}" "${flags[@]}" test.c -o "$tmp/test"
"$tmp/test"
"${CC:-cc}" "${flags[@]}" tri.c first_fit.c bench.c -o "$tmp/bench"
python3 check.py "$tmp/bench"
"${CC:-cc}" "${flags[@]}" -pthread thread_test.c tri.c -o "$tmp/threads"
"$tmp/threads"
