# Regional allocator

The [Python allocator](../scripts/regional_allocator.py) realizes the
width in [`regional_upper`](../ThreeSize/Finite.lean) for every nonnegative
integer budget. From the repository root, use Python 3.10 or later.

```python
from scripts.regional_allocator import Allocator

pool = Allocator(2700)
assert pool.H == 4855
a = pool.alloc(1)
b = pool.alloc(3)
pool.free(a)
c = pool.alloc(2)
assert pool.live == 5
pool.free(b)
pool.free(c)
```

The budget `pool.m`, reserved width `pool.H` and current load `pool.live`
are measured in payload positions. An allocation returns a zero-based
integer address. Every position of the block remains reserved until a
call to `free` with its starting address. Sizes outside 1, 2 and 3,
requests exceeding the live budget and invalid releases raise `ValueError`.
The caller must serialize access and discard released addresses.
The allocator tracks placements and stores no user data.

## How the policy works

[Base plans](../scripts/plans.py) cover budgets 0 through 183.
For a larger budget, subtract 164 until the remainder lies between 20
and 183. Each subtraction reserves a group of width 295 consisting of
eight copies of D, six of J and one of L. Its guaranteed thresholds
sum to 164 for each size. This decomposition preserves the rounding
in [`regionalWidth`](../ThreeSize/RegionalDefs.lean).

The allocator keeps a directory of regions with load below the threshold
for each size. For every permitted arrival at least one such region
exists, since the thresholds add. A fixed list accepts any free listed
start. A region with placement restrictions tries listed starts in
address order and accepts a candidate if the resulting board belongs
to its language. A release updates only the owning region.

The [mask solver](../scripts/cell_tries.py) starts with disjoint packings
and excludes words that fail an insertion or release obligation. It
shares common suffixes in a trie. Each mask is solved on first use and
its packed transitions are shared across allocator instances. Lean
[checks the tries](../ThreeSize/CellTrie.lean) directly. The upper bound
is unconditional. The lower bound for independent regions uses the
finite exclusion hypotheses of `regional_optimal`.

## Checks and table storage

```sh
python3 scripts/cell_tries.py
python3 scripts/test_regional_allocator.py
python3 scripts/regional_allocator.py
```

The checks compare the mask solutions with the Lean witnesses. A separate
scan verifies every release and computes the minimum blocking loads of
the packed tables. The allocator tests exercise all budget residues and
check live intervals for overlap on reproducible traces. The last command prints transition
storage in bytes. Each node has one unsigned short child index per
symbol, including the hole. For each profile with an
[archived strategy](../research/five_batches/), the report prices its
nodes at the same index width. Strategies for a profile may allow
different boards. The measurement excludes Python object overhead,
temporary solver storage, region directories, live addresses and payload.
