# Online storage allocation with three block sizes

**[Read the manuscript](papers/three_sizes.pdf)** · [Hand proofs](papers/by_hand.pdf) · [LaTeX source and build instructions](manuscript/) · [Verification guide](docs/verification.md)

How much memory must an allocator reserve if live blocks occupy at most $M$ positions, each request needs one, two or three consecutive positions, and no block can move?

**The unrestricted optimum remains open.** For deterministic allocation with a known budget and hidden lifetimes, the current bounds in this repository are

$$
\frac{1\,205\,241}{687\,637} \leq \rho \leq \frac{295}{164}
\qquad (1.75272854\ldots\ \text{to}\ 1.79878048\ldots).
$$

Here $N(M)$ is the least sufficient arena width and $\rho=\lim_{M\to\infty}N(M)/M$. An adaptive requester sees placements and can release named blocks. Volume includes each arriving block. Addresses are integral and metadata is excluded.

The sharp factor is $7/4$ when arrivals are ordered by size and smaller blocks remain live during each larger-size stage. Even one extra round of releases between pair batches raises the lower bound to $482/275$. In both cases an offline allocator can fit each trace into its peak. The paper uses this separation to study the effect of adaptive releases, then builds an unrestricted allocator from three complementary local policies.

## What can be proved by hand?

The [standalone proof](papers/by_hand.pdf) gives the sharp staged factor, and for arbitrary order proves

$$
\max\{M,M+\lceil(3M-1)/4\rceil-2\}\le N(M)\le \lfloor(9M-4)/5\rfloor.
$$

Sections 2–3 give the unrestricted construction. The 17-position cell accepts units and pairs below load 10 and triples below load 9. The proof counts the positions forced by a blocked request. Three such cells and a dedicated triple give equal thresholds 30 in width 54. Corollary 6 proves that the cell itself has minimum width for its profile. The proof uses a separate remainder table for finite budgets. The staged tables and the cell were originally found by search. The proofs in this note can be checked without software.

The tighter unrestricted interval above and the four-batch separation still use computer-assisted arguments.

## What is established

| Model | Result | Supplementary detail |
| --- | --- | --- |
| Three ordered stages | Exact leading factor $7/4$. The offline optimum equals the peak. | [Section 4 and Appendix A](papers/by_hand.pdf) |
| Arbitrary order, hand proof | Lower factor $7/4$ and upper factor $9/5$ | [Full hand argument](papers/by_hand.pdf) |
| Sizes up to $h$ | Weighted extension for every $h\ge 3\cdot 2^k$ | [Hand proof, pp. 10–13](papers/allocation_hand_proof.pdf), two levels of precision |
| Fixed permitted starts, every free choice safe | Exact width $\lceil(11M-14)/6\rceil$, with $N_{\rm fixed}(1)=1$ and $N_{\rm fixed}(4)=6$ | [Hand proof, pp. 16–18](papers/allocation_hand_proof.pdf) |
| One additional release round between pair batches | Lower bound $482/275>7/4$. Sharp for the numerical test in that paper | [Four-batch certificate](papers/allocation_four_batches.pdf) |
| Arbitrary arrivals and releases | Bounds above, with explicit finite inequalities | [Five-batch certificates, pp. 1–6](papers/allocation_five_batches.pdf) |
| Independent regions of width at most 23, with additive guarantees | Exact limiting factor $295/164$ in this class | [Regional exclusion, p. 7](papers/allocation_five_batches.pdf) |

In the staged model, arrival sizes are nondecreasing. Within one stage any block of that size can be freed and its space reused. Smaller blocks stay live between the first and last arrivals of the current stage. Arbitrary releases are allowed between stages. The four-batch adversary can free earlier units in the middle of the pair stage. That single change separates the two guarantees.

For arbitrary order and $M\ge 2$ the finite bounds are

$$
\left\lceil\frac{4\,820\,964M-6\,271\,287}{2\,750\,548}\right\rceil
\le N(M) \le
\left\lfloor\frac{295M-193}{164}\right\rfloor .
$$

The three earlier working papers linked in the table preserve the intermediate proofs. The [consolidated manuscript](papers/three_sizes.pdf) gives the current statements, the proof dependencies and the systems evaluation in one place.

## Open questions

Section 6 gives four research problems. The most direct route to the unrestricted optimum is a single inequality. For a width-$n$ allocator that must accept sizes 1, 2 and 3 when the current volume is below $a,b,c$ respectively, must

$$
70a + 63b + 162c \leq 164n
$$

always hold? The [balancing argument](docs/optimality.md) proves that a violation at any width yields a better repeating construction. Width 24 is the first case beyond the exclusion search. The other questions concern repeated pair refills, a bound on the volume freed during the pair stage, and the memory needed to represent a policy.

## A C pool for bounded workloads

[Pages 23–26 of the hand proof](papers/allocation_hand_proof.pdf) compare the compact $9/5$ policy with address-ordered first-fit. [The C11 implementation](systems/README.md) uses caller-provided memory and has bounded search depth. A separate implementation of the $295/164$ policy is available in Python.

For 2,700 live granules of 64 bytes each, the C pool needs **314,152 bytes** including its private state and all policy tables. First-fit needs **326,400 bytes of payload** on a constructed sequence. The paper gives a positive difference for every supported peak from 256 through 122,910 at granule sizes of at least 64 bytes on the measured ABI.

First-fit needed only the peak on two recorded SQLite traces. The small-allocation overlay ran about 16% slower on the prepared-statement workload. The evidence supports worst-case provisioning for a dedicated pool. We have no evidence of a general SQLite performance gain or a kernel deployment.

## Reproduce the results

Use Linux with Python 3.10+, NumPy, Bash, GNU coreutils, gzip, a C11 compiler with POSIX threads and g++ with C++17 support. Leave Python and C++ assertions enabled.

```sh
bash verify.sh
```

The default run checks the printed proof and timing tables, the C pool, the recorded trace widths, artifact hashes, the staged tables and allocator, both unrestricted certificates, the region strategies, the balancing identities and coverage of the regional case index. It does **not** solve the regional safety games again. For the separate, more expensive regional optimality claim, use one of the following commands.

```sh
# Consolidated search, one worker by default
bash verify.sh --regional

# Reproduce the staged exclusions recorded in the case index
(cd research/five_batches && python3 staged.py --replay)
```

The consolidated search accepts a positive worker count through `JOBS`. Memory use increases with concurrent workers. The [verification guide](docs/verification.md) maps each argument to code and distinguishes the search programs from certificate verification.

## Try the allocator

Run from [research/five_batches](research/five_batches). Addresses returned by the allocator are zero-based.

```python
from allocator import Allocator

pool = Allocator(1000)
assert pool.H == 1797
x = pool.alloc(1)
y = pool.alloc(3)
pool.free(x)
z = pool.alloc(2)
pool.free(y)
pool.free(z)
```

For the $9/5$ policy see the [C API and SQLite experiment](systems/README.md) and the [C++ reference implementation](research/hand_proof/pool.hpp). The theoretical arena bound excludes metadata. The systems comparison accounts for it separately.

## Context and status

[Robson (1971)](https://doi.org/10.1145/321650.321658) studied the general online game. [Li, Leong and Quek (2004)](https://doi.org/10.1007/978-3-540-27798-9_37) report the interval $[5/3,23/12]$ for the three-size online problem in Theorem 3. Their $1.7$ result concerns offline allocation. The [literature review](papers/allocation_hand_proof.pdf) on pages 14–15 explains the model comparison and limits of the priority search.

The manuscript is a research draft with hand arguments and computer-assisted proofs. It has not undergone external peer review or Lean formalization.
