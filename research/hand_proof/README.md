# Online dynamic storage allocation

Read [the three-stage paper](../../docs/paper/allocation_hand_proof.pdf). This package contains mathematical arguments, reference implementations and replay checks. The [proof guide](../../docs/results.md) links the corresponding Lean statements and specifies the scope of the paper arguments.

## Results and evidence

| Claim | Pages | Check |
| --- | --- | --- |
| Sharp 7/4 for three ordered stages with known peak, finite upper floor(7M/4)+1 | 1–8 | lower.py, staged.py |
| Peak unknown, exact offline comparison and bounded freeing | 8–9 | Direct arguments |
| Unrestricted lower bounds at maximum sizes 3 times powers of two | 10–13 | Printed half-cost table. The stronger precision-16 version requires weighted16.json.gz |
| Source and priority assessment | 14–15 | Linked references in the paper |
| Exact optimum for universal choice among fixed permitted starts | 16–18 | fixed.py |
| Unrestricted deterministic upper floor(9M/5) with known peak | 19–22 | arbitrary.py, verify_masks.py |
| First-fit witness, C pool, metadata and SQLite workloads | 23–26 | [systems](../../systems/README.md) |

The staged model permits arbitrary same-size reuse and arbitrary frees between stages. Earlier sizes stay live between the first and last allocations of the current size. All live blocks are immovable and unsplittable. Lifetimes are hidden. The [five-batch paper](../../docs/paper/allocation_five_batches.pdf) improves both unrestricted bounds.

The main proofs are finite inductions with the arithmetic and the necessary tables printed in the draft. Several tables were discovered computationally. No search program has to be trusted for the hand arguments. The precision-16 refinement of Theorem 3 is a separate computer-assisted result. No priority guarantee or external peer review is implied.

## Replay

From this directory run the following with Python 3.10 or newer, Bash and a C++17 compiler. The mathematical checks use the Python standard library. Keep assertions enabled.

```sh
bash replay.sh
```

The recorded output is in replay.log. `independent.py` explicitly maximizes over deletion subsets on short boards and checks both weighted tables with a second implementation. The tests in test.py compute worst waste from the last survivor endpoint, separately from the three-coordinate profile used in the paper. The C++ checks simulate allocation and release using an independent occupancy array.

The optional commands below recreate the two machine-readable weighted tables. Each command replaces the corresponding local JSON file. The second takes longer and needs more memory than verification.

```sh
python3 weighted.py --small --build
python3 weighted.py --build
```

The optional report.py uses ReportLab, Lato and DejaVu. Adapt the font paths at its top for another system. It reads staged.log, the printed table inputs and the measurements in systems/results, and writes the PDF to `docs/paper/`.

## Using the code

For the known-budget staged allocator, `staged.layout(M)` gives the possible unit positions as a string of zeros and ones. Use any unoccupied ones, recycling them. At the first pair request call `staged.plan(M,S)` with the set of live zero-based unit indices. It returns all reusable pair starts. At the first triple request, partition each remaining free gap from its left into reusable triples. Planning costs O(M) time and storage at stage changes. No future events are used.

For the arbitrary-order prototype, the following chooses the adaptive policy. Passing false as the third Pool argument selects the fixed-start layout.

```cpp
#include "pool.hpp"
int main() {
    three::Policy policy;
    three::Pool pool(policy, 36000, true);
    auto h = pool.allocate(3);
    pool.release(h);
}
```

The policy must outlive the pool. Supply backing storage for the returned indices, serialize updates and free each valid handle exactly once. The prototype accepts integer budgets from 1 to 1,000,000,000 subject to available memory. Metadata and handles are outside arena-width accounting. For a separate C implementation, trace replay and a SQLite overlay, see [the systems experiment](../../systems/README.md).
