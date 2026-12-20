# Successive refills in online contiguous storage allocation

This research package studies deterministic online allocation of nonmoving blocks of lengths 1, 2 and 3 with hidden lifetimes. Read [the five-batch paper](../../docs/paper/allocation_five_batches.pdf) for the proof. The [Lean proofs](../../docs/results.md) cover the unrestricted upper bound. The five-batch lower bound uses the external certificates in this directory.

## Main verification

Run the following commands in the unpacked folder. Use Python 3.10 or newer with NumPy, a C++17 compiler named g++, Bash and gzip. Leave assertions enabled.

```sh
bash check.sh
```

This verifies both unrestricted bounds, including all regional strategy certificates used in the upper construction. The separate regional optimality search below is unnecessary for these two bounds. The captured verification output is in [verification.txt](verification.txt). The integer identities on page 8 are checked by [balance.py](balance.py). Its balance function requires an independently established feasible input profile.

The allocator accepts a live budget and returns an integer start address. Releases use that address. The arrays describe the arena. The Python objects holding policy and ownership data are outside the space model.

```python
from allocator import Allocator
arena = Allocator(929)
x = arena.alloc(1)
y = arena.alloc(3)
arena.free(x)
z = arena.alloc(2)
print(arena.H, y, z)
```

### Upper certificates

Each .dag file begins with a root identifier and the number of nodes. The following rows are children in order 0, 1, 2, 3. Node 0 denotes the empty language, node 1 the empty word. These two rows are placeholders. A block symbol consumes its physical width and a hole consumes one position. The program checks releases by language inclusion and insertions by minimum volume in a language difference. The separate tests on fixed starts verify a charging argument for all possible overlaps. No enumeration of whole histories is needed.

The groups D, J, L are sufficient for the limiting upper bound. The other strategies and tails improve the finite result. Verification checks all exceptional budgets and the integer reductions to the repeating groups. All tables were produced by finite safety games or by integer combinations. The independent check never relies on optimality of those searches.

### Lower certificates

The file machine.py constructs the machine for 2F minus volume. Its outgoing edges include all terminal corrections. Empty pending suffixes are impossible, so any finite lower bound there is valid. All large integers in certificates are checked literally.

The file g.gz contains the state families and their transition witnesses. Each represented row is a vector plus an integer shift. The script check_g.py verifies the componentwise inequalities and retains the minimum slack across every witness on each edge. The files colors, graph and potential certify the switch accounting. The graph can be any partial binary automaton satisfying these checks and the second certificate. Identifying strongly connected components was a search heuristic.

The checker check_k.cpp uses the same generated transitions and graph. The compressed certificate k.gz stores a nested family for each outer state. A list entry (i,s) refers to object i from the next inner level with shift s. Innermost rows are normalised to have clear entry 0 equal to zero. The first maximum and the clear part of the middle minimum have value zero at that readout before shifts in the next level. The outermost list uses shifts measured in units of 1/33. The checker verifies the normalizations and a nonnegative final readout.

For a source and a target object, the comparison routine returns the extra additive credit sufficient for the source to dominate the target after the indicated prepend. For rows this is the largest deficit across columns, minimized over keeping or deleting one whole symbol. At a maximum, take the worst target item and its best source witness. At a minimum, take the worst generated source option and its best lower bound among the target items. In both cases add the target shift and subtract the source shift. The minimum handles clear and pending continuations separately. These inequalities preserve the correct order of the game quantifiers.

A certificate edge specifies one source choice per target outer item. The identity action verifies the starting family for each graph vertex. On a binary input u the final check is that 33 times the required credit plus 205u minus 20 plus the destination shift is at most the source shift. All operations in these checks are integral.

## Regional search

The separate finite search is computationally heavier. Run it from this directory with a positive worker count suited to the available memory. A single worker minimizes peak memory.

```sh
python3 regional.py --list
python3 regional.py 1
python3 exact.py 1
```

The filter enumerates every binary layout up to physical length 23. It retains the least violating triple threshold for each feasible width and pair of smaller-size thresholds. A componentwise weaker profile at the same width suffices for exclusion. If adjoining a certified region gives a violation at a larger width through 23, descending induction eliminates the original profile.

For each remaining case, `regional.cpp` computes two projected safety games and then a full game if needed. A projected state is reachable by deleting every block of the omitted size. The projection of any reachable set is closed under all remaining obligations. The initial residue limits are necessary because a new batch of just one size must be possible after arbitrary releases. At subsequent steps, demand keeps a word if its live volume is high enough to remove the obligation or an insertion leads into the preceding language. Inward closure keeps a word precisely when every subset of its blocks is accepted. The process terminates because the finite languages decrease. A nonempty fixed point containing the empty board supplies a policy.

The consolidated replay can take substantial time. The case index records which equal or weaker thresholds were actually excluded in those runs. The programs use ordinary exact enumeration and integer comparisons, with no external solver, tolerance or hash-only state identification.

[`exact.py`](exact.py) uses the solver and residue table from `regional.py`. It requires the nonnegative slack bound from that search. It checks the missing slacks 1, 2, 3, 4, 8 and 9 and the complementary profiles of widths summing to 32. This supplies the [regional lower-bound hypotheses](../../docs/results.md#regional-optimum-and-the-local-hypotheses). The integer argument to each script sets the worker count.

## Recreating the proof document and search

The optional report.py uses ReportLab and the font locations in its header. It writes the PDF under `docs/paper/`. For the lower searches, run check_g.py, then compile search_g.cpp and search_k.cpp separately using C++17. The Python script machine.py emits the transition table with a dummy one-state graph for the G search. The K search uses input.dat produced by check_g.py.

```sh
g++ -std=c++17 -O3 search_g.cpp -o search_g
g++ -std=c++17 -O3 search_k.cpp -o search_k
python3 machine.py | ./search_g 33 119 -11 0 rebuilt_g
./search_k 2 1 2 20 120 rebuilt_k < input.dat
```

The supplied checks use the packaged certificates. The optional searches are unnecessary for verification.

The case index can also be checked with the original search variants. Run `python3 staged.py` to regenerate the candidate list and check the coverage, or `python3 staged.py --replay` to repeat each recorded exclusion. The latter can be slow. All variants use downward closure. The base search tries the sizes (1,2), then (2,3), then all sizes. The caps variant interchanges the first two tests and bounds the number of live units by a. The pair variant starts by requiring only pair refills after arbitrary deletions from the initial units, then tries (2,3). The both variant uses both residue constraints and checks that same first test, (2,3), (1,2) and then the full game. The projection variant uses the three stages of the consolidated regional replay. A local exit code identifies the first unsuccessful stage. The pair and both variants start numbering at −1. Others start at zero. These codes are recorded program results, distinct from shell exit statuses.
