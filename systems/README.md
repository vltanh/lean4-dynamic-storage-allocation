# A bounded pool for one, two or three contiguous granules

Use this pool when a client knows an upper bound on **rounded live volume** and a failed allocation matters more than typical utilization. It implements the 9/5 construction from [the hand proof, pages 19–26](../docs/paper/allocation_hand_proof.pdf). The smaller theoretical upper bound in the five-batch paper uses a different policy.

## Interface

Build with a C11 compiler supporting GCC-compatible 64-bit count-leading-zero and count-trailing-zero intrinsics. The pool holds indices. Supply an aligned contiguous payload arena separately. No payload header, per-allocation metadata allocation, general heap call or external lookup table is needed.

```c
#include "tri.h"
#include <stdlib.h>

enum { M = 2700, G = 64 };
static tri_pool pool;
static uint64_t scratch[TRI_WORDS(M)];
_Alignas(G) static unsigned char arena[(9*M/5)*G];

int main(void) {
    if (sizeof arena < (size_t)G*tri_capacity(M)) return 1;
    if (!tri_init(&pool, M, scratch, TRI_WORDS(M))) return 1;
    uint32_t i = tri_alloc(&pool, 3);
    if (i == TRI_NONE) return 1;
    unsigned char *p = arena + (size_t)G*i;
    p[0] = 42;
    return tri_size(&pool, i) == 3 && tri_free(&pool, i, 3) ? 0 : 1;
}
```

The example uses a compile-time upper bound for the arena. To match the byte counts in the paper, provide exactly `tri_capacity(M)*G` bytes, checking the multiplication for overflow. Choose a base and granule size that meet every client’s alignment. For a nonempty request of `n` bytes, use `1+(n-1)/G` granules. Reject or route larger requests elsewhere before narrowing the length. A copying resize may require both blocks at once.

- Supported budgets are 1 through 122,910. For 1 through 30 use a null scratch pointer and zero words. Do not declare a zero-length array.
- Callers serialize all operations on one pool, including size queries. Use the same lock for any admission checks. The implementation has no internal locks. `thread_test.c` demonstrates caller-owned locking.
- A returned start of zero is valid. Invalid sizes and over-budget requests return `TRI_NONE`. An admitted allocation always has a candidate by the threshold proof.
- Free each live block once. The API checks membership and length. It cannot detect an old index reused for a later object of the same size. No compaction or partial free is supported.
- The two-level directory covers 4,096 groups of 54 positions. Each group is three 17-position cells and one dedicated triple. The per-group bits test whether a unit or pair can enter and whether a triple can enter. The fixed remainder uses at most 53 positions. See [tri.c](tri.c) and [the policy generator](generate.py).

## Interpreting the comparison

For a peak of 2,700 granules and 64 bytes per granule the pool reserves 4,859 granules. Add 2,232 bytes of private state and 944 shared table bytes to obtain 314,152 bytes. Address-ordered first-fit needs at least 326,400 bytes of payload on the constructed trace, for a difference of **12,248 bytes**. The accounting excludes executable code, stack, padding, locks and application records. First-fit is charged zero metadata in this comparison.

For every supported peak of at least 256 granules and every granule size of at least 64 bytes, the byte difference is positive on the paper’s adversarial family on the measured ABI. The guarantee depends on the peak, sizes, contiguity and release contract. On the two SQLite traces first-fit fit in exactly the peak. The extra reserve and additional work are real costs. This is a worst-case provisioning result.

## Reproduce

Run from this directory. The checks need Bash, Python 3.10+, a C11 compiler and POSIX threads. The archived SQLite traces are sufficient. Keep assertions enabled.

```sh
bash check.sh
SANITIZE=1 bash check.sh
python3 measure.py
```

The second command enables AddressSanitizer and UndefinedBehaviorSanitizer on the test harnesses. Hosts that cannot run LeakSanitizer under a debugger can set `ASAN_OPTIONS=detect_leaks=0`. The final command summarizes the recorded data. To run a fresh experiment on Linux, install the SQLite 3 development headers and library, select an available logical CPU and give a **new** output directory.

```sh
taskset -c 3 python3 measure.py /tmp/three-size-run
```

Override `CC`, `SQLITE_CFLAGS` and `SQLITE_LIBS` if needed. The recorded build used the SQLite 3.46.1 public header declarations from [the matching source tag](https://github.com/sqlite/sqlite/blob/version-3.46.1/src/sqlite.h.in) with version fields filled in, linked to Debian’s installed `libsqlite3.so.0`. Timings and the callbacks SQLite issues can vary across hosts, builds and versions.

### What is measured

- [measurements.json](results/measurements.json) includes the host, flags, raw times and counts. The PDF consumes these samples. Each replay sample is the elapsed nanoseconds for `rounds * events` operations. The SQLite samples are elapsed nanoseconds for five complete workloads each.
- [traces.py](traces.py) generates the construction and two synthetic lifetime patterns. The random seed is 8713. All traces drain completely. The compressed SQL traces contain signed lengths and reusable integer IDs, without addresses or payload. Positive lengths allocate. Negative lengths release the named block. The overlay uses its original pool offsets as IDs, never as required placements on replay.
- [bench.c](bench.c) validates disjoint intervals and first-fit agreement before timing. First-fit capacity on a trace equals its high-water mark. The plain and indexed implementations use the same word-level tests, including cross-word placements. Both also run with capacity limited to the C pool’s width to check for failures. Only completed runs are timed. Replay reports combined allocation and free costs with known sizes. It measures neither individual tail latency nor lock contention.
- [sqlite_demo.c](sqlite_demo.c) is a single-threaded example of [SQLite’s allocator API](https://sqlite.org/c3ref/mem_methods.html). It installs callbacks in a fresh process, delegates requests over 192 bytes, and restores the original allocator after shutdown. Small requests cannot spill. An initial 30,000-granule calibration determines each trace’s budget. Live deployment requires an independently justified limit. The overlay changes rounding and resize behavior, so the whole-application comparison measures their combined effect. Trace I/O is off during timing. The two workloads exercise actual SQLite code on generated data.
- [test.c](test.c) compares the packed insertion routine against explicit interval and forbidden-set tests on every locally admissible board through load 11. [check.py](check.py) checks every supported budget’s byte inequality where applicable, replays selected finite witnesses and validates all recorded trace widths. Running these checks does not require reproducing any particular timing.
