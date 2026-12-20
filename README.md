# Online storage allocation with three block sizes

**[Read the AMS-style manuscript](papers/three_sizes.pdf)** · [Computational companion](papers/supporting_results.pdf) · [LaTeX sources](manuscript/) · [Verification guide](docs/verification.md)

An allocator knows a bound $M$ on live volume. It places each arriving block of length 1, 2 or 3 immediately into consecutive integer positions. The requester sees the placements and may release named blocks. Blocks cannot move and their lifetimes are hidden. How much space is enough, and which free addresses should an allocator decline?

Section 2 places the two historical endpoints $5/3$ and $23/12$ in this game. The new hand proofs reduce the gap from $1/4$ to $1/20$. The exact answer for arbitrary order remains open.

## Main results

The proofs in the manuscript are self-contained. Some finite tables were discovered by search. The paper prints the tables, the recurrences and the checks needed to verify them by hand.

| Requests | Placement choices | Leading factor |
| --- | --- | --- |
| Three ordered stages | Any deterministic allocator | Exactly $7/4$ |
| Arbitrary order | Any deterministic allocator | Between $7/4$ and $9/5$ by hand |
| Arbitrary order | Fixed start lists plus the paper's 17-position cells, with every legal choice safe | Exactly $9/5$ |
| Arbitrary order | Fixed start lists, with every free listed start safe | Exactly $11/6$ |

In the staged game, arrival sizes are nondecreasing. Smaller blocks remain live between the first and last arrival of each stage, and arbitrary releases are allowed between stages. The offline optimum on each such trace equals the peak.

For arbitrary order, let $N(M)$ be the least sufficient width, excluding metadata. Theorem 1.1 gives

$$
\max\{M,M+\lceil(3M-1)/4\rceil-2\}\le N(M)\le \lfloor(9M-4)/5\rfloor.
$$

The proof selects surviving units before seeing any pair placements. The same inequality shows that the cell used in the upper bound has minimum width for its guarantees. Each 17-position cell accepts units and pairs below load 10 and triples below load 9. Three cells and one dedicated triple provide all three guarantees at load 30 in width 54. The [shorter hand proof](papers/by_hand.pdf) covers these results separately.

### The cost of placement restrictions

Section 7 proves that fixed lists alone require exactly $\lceil(11M-14)/6\rceil$ positions, except at $M=1,4$, where they require 1 and 6. Every choice among free listed options must be safe. A strategic tie-breaking rule can change the problem.

Allow at most $p$ copies of the 17-position cell, keep all remaining starts on fixed lists, and require safety for every legal choice of component and start. Theorem 7.2 determines the optimal width $H_p(M)$ to within one position for every $M,p$. For $p=\lfloor\lambda M\rfloor$ its exact leading factor is

$$
\frac{11}{6}-\frac{1}{3}\min\{\lambda,1/10\}.
$$

Theorem 7.3 applies to arbitrary policies, including those that remember history. To achieve $9M/5+O(1)$ width, at least $M/90-O(1)$ placement options must be set aside before every disjoint combination of the remaining options within budget is allowed. This counts placement options independently of the memory used to encode the policy.

## The unrestricted gap

**The exact unrestricted factor remains open.** The [companion report](papers/supporting_results.pdf) uses computer-assisted proofs to narrow the interval for $\rho=\lim_{M\to\infty}N(M)/M$ to

$$
\frac{1\,205\,241}{687\,637} \leq \rho \leq \frac{295}{164}.
$$

One additional release round between two batches of pairs already raises the lower bound to $482/275>7/4$ while preserving offline equality with the peak. A third pair batch gives the displayed lower endpoint. The upper endpoint uses regions of widths 17, 21 and 23. It is optimal for independent regions of width at most 23 when their guarantees are added.

For arbitrary order and $M\ge 2$ the certified finite bounds are

$$
\left\lceil\frac{4\,820\,964M-6\,271\,287}{2\,750\,548}\right\rceil
\le N(M) \le
\left\lfloor\frac{295M-193}{164}\right\rfloor .
$$

The earlier technical notes preserve the [weighted extension to larger sizes](papers/allocation_hand_proof.pdf), [four-batch argument](papers/allocation_four_batches.pdf) and [five-batch certificates](papers/allocation_five_batches.pdf).

## Open questions

Section 9 formulates six problems.

1. Must every width-$n$ policy accepting requests below thresholds $(a,b,c)$ satisfy $70a+63b+162c\le164n$? This would establish $\rho=295/164$. The [balancing argument](docs/optimality.md) turns any violation into a better allocator. Width 24 is the first case beyond the exclusion search.
2. Do repeated pair batches between an initial batch of units and a final batch of triples suffice to force the unrestricted factor?
3. What is the minimum number of exceptional options per unit of budget at factor $9/5$? The present interval is $[1/90,3/10]$.
4. Does permitting any fixed positive fraction of the units to disappear during the pair stage raise the limiting factor above $7/4$?
5. When does the one-position rounding gap in Theorem 7.2 occur?
6. Can a short explicit rule with a hand proof beat $9/5$? Can the sharper policy be represented compactly?

## A C pool for bounded workloads

[Section 8.3 of the manuscript](papers/three_sizes.pdf) and [Section 5 of the companion](papers/supporting_results.pdf) compare the compact $9/5$ policy with address-ordered first-fit. [The C11 implementation](systems/README.md) uses caller-provided memory and has bounded search depth. A separate implementation of the $295/164$ policy is available in Python.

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

[Robson (1971)](https://doi.org/10.1145/321650.321658) studied the general online game. [Li, Leong and Quek (2004)](https://doi.org/10.1007/978-3-540-27798-9_37) report the interval $[5/3,23/12]$ for the three-size online problem in Theorem 3. Their $1.7$ result concerns offline allocation. Section 2 of the [paper](papers/three_sizes.pdf) reconstructs both endpoints in the stated game and compares peak-based bounds with offline benchmarks. It treats the 2004 paper as a source reporting the interval and leaves priority for the individual endpoints unassigned.

These are research drafts. The main results have hand proofs. The sharper bounds in the companion rely on finite computations. The work has not undergone external peer review or Lean formalization.
