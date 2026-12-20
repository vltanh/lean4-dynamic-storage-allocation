"""Check the finite exclusions for the exact additive width.

Run after regional.py, which establishes nonnegative slack and builds the
regional solver. A successful solver exit with stage 3 means feasible.
"""
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import sys


def slack(n, a, b, c):
    return 164*n - 70*a - 63*b - 162*c


def candidate(n, a, b, c):
    # Single-size refills bound each threshold. The survivor inequality
    # holds independently of the regional selection and the other filters.
    return (all(0 <= x <= n for x in (a, b, c))
            and 2*a + b + 4*c <= 4*n and slack(n, a, b, c) >= 0)


@cache
def possible(profile):
    n, a, b, c = profile
    arcs = Path('residue.dat').read_text()
    out = subprocess.check_output(['./regional', str(n)], text=True,
                                  input=arcs + f'{a} {b} {c}\n')
    *row, stage = map(int, out.split())
    if tuple(row) != profile or stage not in range(4):
        raise ValueError(out)
    return stage == 3


def gap_cases():
    for n in range(1, 24):
        for a, b, c in product(range(n+1), repeat=3):
            p = n, a, b, c
            if slack(*p) in (1, 2, 3, 4, 8, 9) and candidate(*p):
                yield p


def split_cases():
    # Interchange the two sides when the chosen side is wider than 16.
    for n in range(9, 17):
        for a, b, c in product(range(n+1), repeat=3):
            x = n, a, b, c
            y = 32-n, 19-a, 18-b, 17-c
            if candidate(*x) and candidate(*y):
                yield x, y


def check_split(pair):
    if all(map(possible, pair)):
        raise ValueError(f'Width 32 serves budget 19 by composition of {pair}')


def check_gap(profile):
    if possible(profile):
        raise ValueError(f'Unexpected attainable slack at {profile}')


if __name__ == '__main__':
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 1) as pool:
        list(pool.map(check_gap, gap_cases()))
        print('Excluded the missing slacks in each width through 23.', flush=True)
        list(pool.map(check_split, split_cases()))
        print('Excluded complementary profiles for budget 19 at width 32.')
