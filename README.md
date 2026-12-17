# Online dynamic storage allocation

How much memory must an allocator reserve if live blocks occupy at most $M$ positions, each request needs one, two or three consecutive positions, and no block can move?

**The unrestricted optimum remains open.** For deterministic allocation with a known budget and hidden lifetimes, the current bounds in this repository are

$$
\frac{1\,205\,241}{687\,637} \leq \rho \leq \frac{295}{164}
\qquad (1.75272854\ldots\ \text{to}\ 1.79878048\ldots).
$$

Here $N(M)$ is the least sufficient arena width and $\rho=\lim_{M\to\infty}N(M)/M$. An adaptive requester sees placements and can release named blocks. Volume includes each arriving block. Addresses are integral and metadata is excluded.

**Start with [the hand proof](papers/allocation_hand_proof.pdf)** for the effect of adding a middle size. For the strongest bounds, read [the five-batch paper](papers/allocation_five_batches.pdf). For the exact remaining question, see [the balancing argument](docs/optimality.md).

## What is established

| Model | Result in this draft | Evidence |
| --- | --- | --- |
| Three ordered stages | Exact leading factor $7/4$. The offline optimum equals the peak. | [Hand proof, pp. 1–9](papers/allocation_hand_proof.pdf) |
| Sizes up to $h$ | Weighted extension for every $h\ge 3\cdot 2^k$ | [Hand proof, pp. 10–13](papers/allocation_hand_proof.pdf), two levels of precision |
| Fixed permitted starts, every free choice safe | Exact width $\lceil(11M-14)/6\rceil$, with $N_{\rm fixed}(1)=1$ and $N_{\rm fixed}(4)=6$ | [Hand proof, pp. 16–18](papers/allocation_hand_proof.pdf) |
| One additional release between two pair batches | Lower bound $482/275>7/4$. Sharp for the numerical test in that paper | [Four-batch certificate](papers/allocation_four_batches.pdf) |
| Arbitrary arrivals and releases | Bounds above, with explicit finite inequalities | [Five-batch certificates, pp. 1–6](papers/allocation_five_batches.pdf) |
| Independent regions of width at most 23, with additive guarantees | Exact limiting factor $295/164$ in this class | [Regional exclusion, p. 7](papers/allocation_five_batches.pdf) |

In the staged model, arrival sizes are nondecreasing. Within one stage any block of that size can be freed and its space reused. Smaller blocks stay live between the first and last arrivals of the current stage. Arbitrary releases are allowed between stages. The four-batch adversary can free earlier units in the middle of the pair stage. That single change separates the two guarantees.

For arbitrary order and $M\ge 2$ the finite bounds are

$$
\left\lceil\frac{4\,820\,964M-6\,271\,287}{2\,750\,548}\right\rceil
\le N(M) \le
\left\lfloor\frac{295M-193}{164}\right\rfloor .
$$

The earlier papers preserve intermediate results and their proofs. The five-batch paper supersedes both unrestricted endpoints.

## Reproduce the results

Use Linux with Python 3.10+, NumPy, Bash, GNU coreutils, gzip and g++ with C++17 support. Leave Python and C++ assertions enabled.

```sh
bash verify.sh
```

The default run checks artifact hashes, the staged tables and allocator, both unrestricted certificates, the region strategies, the balancing identities and coverage of the regional case index. It does **not** solve the regional safety games again. For the separate, more expensive regional optimality claim, use one of the following commands.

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

For the simpler $9/5$ policy see the [C++ implementation](research/hand_proof/pool.hpp). These are reference implementations. The space model excludes metadata. No kernel performance or production deployment claim is made.

## Context and status

[Robson (1971)](https://doi.org/10.1145/321650.321658) studied the general online game. [Li, Leong and Quek (2004)](https://doi.org/10.1007/978-3-540-27798-9_37) report the interval $[5/3,23/12]$ for the three-size online problem in Theorem 3. Their $1.7$ result concerns offline allocation. The [literature review](papers/allocation_hand_proof.pdf) on pages 14–15 explains the model comparison and limits of the priority search.

These are research drafts with hand arguments and computer-assisted proofs. No Lean formalization or external peer review is claimed.
