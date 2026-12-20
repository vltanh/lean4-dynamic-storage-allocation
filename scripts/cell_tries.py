"""Reconstruct suffix languages and check the Lean cell witnesses.

Run without options to compare the tries, or pass --lean J to print the
definitions for region J. The option --forbidden J prints all minimal
forbidden sets of disjoint listed options, each given by start and size.

This reconstruction is independent of the Lean soundness proof. Lean checks
the displayed trie directly, including every release and compulsory arrival.
"""

import argparse
import re
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Each digit gives the allowed sizes at one start by adding bits 1, 2 and 4.
REGIONS = {
    "D": ("56076467777735601", (10, 10, 9)),
    "J": ("42056076467777777735601", (13, 12, 13)),
    "K": ("60460617777777735601600", (12, 13, 13)),
    "B": ("60460617777757753571420", (14, 13, 12)),
    "L": ("604606356063373460420", (6, 12, 14)),
    "A": ("60435717735601", (9, 8, 7)),
    "C": ("71773764637735601", (12, 10, 8)),
    "E": ("713560560637735601", (11, 11, 9)),
    "F": ("713560773560613531", (13, 11, 8)),
    "G": ("56077356061420", (6, 9, 8)),
    "T": ("560773774627735603531", (14, 13, 10)),
}


def solve(mask, thresholds):
    """Descend from all disjoint packings to a deletion-closed fixed point."""
    dead, final = 0, 1
    nodes = [(dead,) * 4, (dead,) * 4]

    @cache
    def branch(children):
        if not any(children):
            return dead
        nodes.append(children)
        return len(nodes) - 1

    @cache
    def combine(i, j, union):
        if i == j:
            return i
        if not i or not j:
            return (i or j) if union else dead
        if i == final or j == final:
            raise ValueError("Languages have different physical widths")
        return branch(tuple(combine(a, b, union) for a, b in zip(nodes[i], nodes[j])))

    @cache
    def demand(i, need, k):
        # Keep high-load words and words with a legal size-k extension.
        if not i or need <= 0:
            return i
        if i == final:
            return dead
        options = [demand(j, need - b, k) for b, j in enumerate(nodes[i])]
        first = nodes[i][k]
        for _ in range(1, k):
            first = branch((first, dead, dead, dead))
        options[0] = combine(options[0], first, True)
        return branch(tuple(options))

    @cache
    def inward(i):
        # Keep a word precisely if all its subboards belong to the language.
        if i < 2:
            return i
        holes = nodes[i][0]
        options = [inward(holes)]
        for j in nodes[i][1:]:
            options.append(combine(inward(j), inward(holes), False))
            holes = nodes[holes][0]
        return branch(tuple(options))

    suffix = [dead] * len(mask) + [final]
    for i in reversed(range(len(mask))):
        options = [suffix[i + 1]]
        for k, bit in enumerate((1, 2, 4), 1):
            options.append(suffix[i + k] if int(mask[i]) & bit else dead)
        suffix[i] = branch(tuple(options))

    root = suffix[0]
    while True:
        previous = root
        for k in (3, 2, 1):
            root = inward(demand(root, thresholds[k - 1], k))
        if not root:
            raise ValueError(f"No policy for {mask}")
        if root == previous:
            break

    result = nodes[:2]

    @cache
    def visit(i):
        if i < 2:
            return i
        result.append(tuple(visit(j) for j in nodes[i]))
        return len(result) - 1

    visit(root)
    return result


def forbidden(mask, nodes):
    """Enumerate disallowed words whose every single deletion is allowed."""
    def walk(i, node, deletions, live):
        if node == 0:
            yield live
            return
        if node == 1:
            return
        for k in range(4):
            if k and not int(mask[i]) & (1 << (k - 1)):
                continue
            child = nodes[node][k]
            smaller = [nodes[v][k] for v in deletions]
            if k:
                released = node
                for _ in range(k):
                    released = nodes[released][0]
                smaller.append(released)
            # If deleting an earlier block has no effect on this suffix,
            # no continuation can make that block essential.
            if 0 in smaller or child in smaller:
                continue
            blocks = live + [(i, k)] if k else live
            yield from walk(i + max(1, k), child, smaller, blocks)

    yield from walk(0, len(nodes) - 1, [], [])


def verify_masks(mask, nodes):
    """Compare the start bits and every minimal obstruction with the C++ policy."""
    text = (ROOT / "research/hand_proof/pool.hpp").read_text()
    allowed, *excluded = [int(s, 16) for s in re.findall(r"(0x[0-9a-f]+)ULL", text)]

    def bits(items):
        return sum(1 << (i + len(mask) * (k - 1)) for i, k in items)

    starts = [(i, k) for i, digit in enumerate(mask) for k in range(1, 4)
              if int(digit) & (1 << (k - 1))]
    if bits(starts) != allowed or {bits(u) for u in forbidden(mask, nodes)} != set(excluded):
        raise ValueError("The C++ masks and the cell language differ")


def lean_rows(prefix, nodes):
    def ref(i):
        return ("dead", "final")[i] if i < 2 else f"{prefix}{i}"

    for i, row in enumerate(nodes[2:], 2):
        yield f"def {ref(i)} := br " + " ".join(map(ref, row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", choices=REGIONS)
    mode.add_argument("--forbidden", choices=REGIONS)
    args = parser.parse_args()
    selected = args.lean or args.forbidden
    for name in ([selected] if selected else REGIONS):
        mask, thresholds = REGIONS[name]
        nodes = solve(mask, thresholds)
        prefix = "z" if name == "D" else name.lower()
        rows = list(lean_rows(prefix, nodes))
        if args.lean:
            print(*rows, sep="\n")
        elif args.forbidden:
            for items in forbidden(mask, nodes):
                print(*(f"{i},{k}" for i, k in items))
        else:
            suffix = {"D": "", "J": "J", "L": "L", "K": "K", "B": "K"}.get(name, "Extras")
            text = (ROOT / f"ThreeSize/Cell{suffix}.lean").read_text()
            stored = re.findall(rf"^def {prefix}[0-9]+ := br .*", text, re.MULTILINE)
            if stored != rows:
                raise ValueError(f"Certificate mismatch in region {name}")
            if name == "D":
                verify_masks(mask, nodes)
            print(f"Verified region {name} for thresholds {thresholds}")


if __name__ == "__main__":
    main()
