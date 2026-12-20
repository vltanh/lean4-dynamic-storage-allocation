"""Generate the suffix witnesses for the mixed-width theorem."""

from pathlib import Path
from math import inf
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'research' / 'hand_proof'))
from fixed import init, step


def scan_graph():
    """Discover suffix shapes. The first coordinate limits legal prepended digits."""
    start = (0, init)
    index, states, graph = {start: 0}, [start], []
    for depth, s in states:
        row = []
        for a in range(2 << depth):
            t, weight = step(s, a)
            dst = min(2, depth + 1), t
            if dst not in index:
                index[dst] = len(states)
                states.append(dst)
            # The new first busy coordinate is the negative of the normalization.
            row.append((index[dst], weight, -t[0][1], -t[1][1]))
        graph.append(row)
    return states, graph


def table():
    """Remember small obstructions only while some continuation can have slack below two."""
    states, graph = scan_graph()
    potential = [0] * len(graph)
    for _ in graph:
        q = [min([0] + [potential[j] + w for j, w, _, _ in row]) for row in graph]
        if potential == q:
            break
        potential = q
    else:
        raise ValueError('negative cycle')

    start = (0, 0, 0, 0, 0)
    todo, index = [start], {start: 0}
    for i, h in enumerate(potential):
        key = (i, 2 - h, 6, 0, 0)
        index[key] = len(todo)
        todo.append(key)

    for i, slack, units, pairs, residue in todo:
        row = []
        for a, (j, w, b, c) in enumerate(graph[i]):
            u = units + a % 2
            if units == 5 and u == 6:
                row.append((0, 0, 0))
                continue
            if slack + w + potential[j] >= 2:
                key = (j, 2 - potential[j], 6, 0, 0)
            else:
                key = (j, slack + w, u, pairs + b, (residue + 1) % 3)
            if key not in index:
                index[key] = len(todo)
                todo.append(key)
            row.append((index[key], b, c))
        depth, (s, t) = states[i]
        yield depth, slack, units, pairs, residue, s, t, row


def costs(vec):
    return '⟨' + ', '.join('none' if x == inf else f'some ({x})' for x in vec) + '⟩'


def render():
    lines = ['module', '', 'public import ThreeSize.RoundingCheck', '',
             '/-! Suffix witnesses for mixed allocation. See scripts/rounding.py. -/',
             '', '@[expose] public section', '', 'namespace ThreeSize.Fixed.Rounding', '',
             'def data : List Entry := [']
    entries = list(table())
    for i, (d, h, u, b, r, s, t, row) in enumerate(entries):
        end = ',' if i + 1 < len(entries) else ']'
        edges = ', '.join(f'({j}, {x}, {y})' for j, x, y in row)
        lines += [f'  ⟨{d}, {h}, {u}, {b}, {r},', f'    {costs(s + (inf,))},',
                  f'    {costs(t)},', f'    [{edges}]⟩{end}']
    lines += ['', 'set_option maxRecDepth 4096 in', 'set_option maxHeartbeats 8000000 in',
              'theorem checked : verify data = true := by decide +kernel', '',
              'end ThreeSize.Fixed.Rounding', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    print(render(), end='')
