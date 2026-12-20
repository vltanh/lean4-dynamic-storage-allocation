"""Find and print Lean witnesses for the regional upper bound."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'research' / 'five_batches'))
from allocator import types

profiles = types | {'B': (23, 14, 13, 12), 'K': (23, 12, 13, 13), 'G': (14, 6, 9, 8)}
order = sorted(profiles, key=lambda i: -sum(profiles[i][1:]) / profiles[i][0])


def width(m):
    w = max(0, (295*m - 224) // 164)
    return w + int(m in (1, 4, 19) or 164*w + 387 - 295*m in (1, 2, 3, 4, 8, 9))


@cache
def search(a, b, c, slack):
    """Cover residual thresholds within the remaining weighted slack."""
    if a + b + c == 0:
        return ()
    for key in order:
        n, x, y, z = profiles[key]
        cost = 164*n - 70*min(a, x) - 63*min(b, y) - 162*min(c, z)
        if cost <= slack:
            rest = search(max(a-x, 0), max(b-y, 0), max(c-z, 0), slack - cost)
            if rest is not None:
                return (key, *rest)
    return None


def plan(m):
    a, b, c = m, max(0, m-1), max(0, m-2)
    blocks = search(a, b, c, 164*width(m) - 70*a - 63*b - 162*c)
    assert blocks is not None and sum(profiles[k][0] for k in blocks) == width(m), m
    return Counter(blocks)


def render():
    plans = [plan(m) for m in range(184)]
    print('module\n\npublic import ThreeSize.Regional\npublic import ThreeSize.CellK')
    print('\n/-! Region multiplicities from scripts/plans.py. -/')
    print('\n@[expose] public section\n\nnamespace ThreeSize.Plan')
    for key in sorted(set().union(*plans)):
        name = 'p' + key
        if key.isdigit():
            _, a, b, c = types[key]
            print(f'\ndef {name} := mask [{", ".join(key)}] {a} {b} {c} (by decide +kernel) (by decide)')
        else:
            lemma = 'cell' if key == 'D' else 'cell' + key
            print(f'\ndef {name} := unitPack {lemma} (by decide)')
    print('\ndef tails : List Pack := [')
    for i, row in enumerate(plans):
        parts = [f'p{k}' if v == 1 else f'(p{k}.copies {v})'
                 for k, v in sorted(row.items()) if v]
        end = ',' if i + 1 < len(plans) else ']'
        print('  ' + (' |>.add '.join(parts) or 'zero') + end)
    print('\nend ThreeSize.Plan')


if __name__ == '__main__':
    render()
