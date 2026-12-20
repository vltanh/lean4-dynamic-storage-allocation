"""Online allocator for the regional width formula, in units of payload."""

from array import array
from functools import cache
from pathlib import Path

if __package__:
    from .cell_tries import REGIONS, solve
    from .plans import plan, profiles, width
else:
    from cell_tries import REGIONS, solve
    from plans import plan, profiles, width


def layout(m):
    """Region multiplicities for the entire budget, including the periodic part."""
    if type(m) is not int or m < 0:
        raise ValueError("budget must be a nonnegative integer")
    groups = max(0, (m - 20) // 164)
    counts = plan(m - 164 * groups)
    if groups:
        counts.update(D=8 * groups, J=6 * groups, L=groups)
    return counts


@cache
def table(name):
    """Packed child indices for a shared policy, or None for a fixed list."""
    if name.isdigit():
        return None
    mask, thresholds = REGIONS[name]
    if (len(mask), *thresholds) != profiles[name]:
        raise ValueError(f"Inconsistent profile for {name}")
    rows = solve(mask, thresholds)
    return memoryview(array("H", (i for row in rows for i in row))).toreadonly()


@cache
def starts(name):
    """Listed starts for each length in ascending address order."""
    mask = name if name.isdigit() else REGIONS[name][0]
    return ((), *(tuple(i for i, digit in enumerate(mask) if int(digit) & bit)
                  for bit in (1, 2, 4)))


def accepts(trie, board):
    """The root is last. Child zero rejects, child one accepts the empty suffix."""
    node = len(trie) // 4 - 1
    i = 0
    while i < len(board):
        k = board[i]
        node = trie[4 * node + k]
        if not node:
            return False
        i += k or 1
    return node == 1


class Allocator:
    """Place sizes 1, 2 and 3. Release by live start address."""

    def __init__(self, m):
        counts = layout(m)
        self.m = m
        self.H = self.live = 0
        self._names = tuple(counts.elements())
        self._base = []
        self._boards = []
        self._loads = []
        self._ready = [{} for _ in range(4)]
        self._owners = {}
        for j, name in enumerate(self._names):
            n = profiles[name][0]
            table(name)
            self._base.append(self.H)
            self._boards.append(bytearray(n))
            self._loads.append(0)
            self.H += n
            self._update(j, 0)
        if self.H != width(m):
            raise RuntimeError("regional layout disagrees with the width formula")

    def _update(self, j, amount):
        self.live += amount
        self._loads[j] += amount
        profile = profiles[self._names[j]]
        for k in (1, 2, 3):
            if self._loads[j] < profile[k]:
                self._ready[k][j] = None
            else:
                self._ready[k].pop(j, None)

    def alloc(self, k):
        """Return the zero-based starting address of an indivisible block."""
        if type(k) is not int or k not in (1, 2, 3) or self.live + k > self.m:
            raise ValueError("invalid size or insufficient live budget")
        j = next(reversed(self._ready[k]))
        name = self._names[j]
        board = self._boards[j]
        trie = table(name)
        for i in starts(name)[k]:
            if any(board[i:i+k]):
                continue
            # During the language test the first symbol consumes the entire block.
            board[i] = k
            if trie is not None and not accepts(trie, board):
                board[i] = 0
                continue
            board[i+1:i+k] = b"\xff" * (k - 1)
            address = self._base[j] + i
            self._owners[address] = j
            self._update(j, k)
            return address
        raise RuntimeError(f"No legal insertion in region {name} at its certified load")

    def free(self, address):
        """Release the complete live block beginning at address."""
        if type(address) is not int or address not in self._owners:
            raise ValueError("expected a live start address")
        j = self._owners.pop(address)
        board = self._boards[j]
        i = address - self._base[j]
        k = board[i]
        board[i:i+k] = bytes(k)
        self._update(j, -k)


def storage_report():
    """Compare transition storage at an identical index width for both encodings."""
    directory = Path(__file__).resolve().parents[1] / "research" / "five_batches"
    print("Region    archived bytes    mask-derived bytes")
    for name in sorted(REGIONS):
        path = directory / f"{name}.dag"
        trie = table(name)
        archived = "n/a"
        if path.is_file():
            with path.open() as source:
                _, rows = map(int, source.readline().split())
            if rows > 1 << (8 * trie.itemsize):
                raise ValueError("archived child index does not fit the comparison format")
            archived = str(4 * rows * trie.itemsize)
        print(f"{name:>6} {archived:>17} {trie.nbytes:>21}")
    print("Packed child indices only. Mask-derived tables are shared across arenas.")


if __name__ == "__main__":
    storage_report()
