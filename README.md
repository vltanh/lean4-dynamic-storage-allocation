# Online storage allocation with three block sizes, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-dynamic-storage-allocation/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-dynamic-storage-allocation/actions/workflows/lean.yml?query=branch%3Amain)

How much space must an online allocator reserve for blocks of lengths $1,2,3$ if it knows the peak live volume $M$ but cannot move a block? Write $N(M)$ for the least sufficient width. Lean proves

$$
\frac74 \le \rho=\lim_{M\to\infty}\frac{N(M)}M\le\frac{295}{164}<\frac{11}6.
$$

This **disproves the equality conjectured by Baeza-Yates**. The predicted $11/6$ is exact when every free start on fixed lists must work. Requiring every start to be divisible by its length costs $23/12$ even when the allocator chooses adaptively. Geometrically spaced copies of the three lengths give an unbounded additive gap from the prediction.

[Manuscript (PDF)](docs/paper/main.pdf) · [Source](docs/paper/) · [Companion](docs/paper/supporting_results.pdf) · [Proof guide](docs/results.md) · [Literature](docs/prior-work.md)

![Repeated six-position patterns in the aligned construction at peak 36. Units at offsets 1 and 4, a pair across the center, and two triples block every aligned triple slot.](docs/figures/alignment.svg)

*In the [aligned construction of Baeza-Yates](docs/prior-work.md#where-the-aligned-construction-fails), a pair at offset 2 meets both triple slots. The requester can force this board regardless of tie breaking. The live volume is 30, so another triple is legal at $M=36$. It has nowhere to go.*

## Definitions

The allocator places each request immediately in consecutive integer positions. The requester sees the addresses and may release any live block. The bound $M$ includes each arrival. Width counts payload positions.

A region has **profile** $(a,b,c)$ when it can accept a unit, a pair or a triple at every load strictly below the respective threshold. At peak $M$ the required profile is $(M,M-1,M-2)$ with subtraction truncated at zero. Regions can add their guarantees. If the total load is below the summed threshold, some region can serve the request.

A **fixed list** specifies permitted starts for each size before play. Every free listed choice must work. Under **global alignment**, a size-$k$ block starts at a multiple of $k$. The allocator may choose any such free interval unless a list restricts it further.

[Board words and releases](ThreeSize/Defs.lean) · [Fixed lists](ThreeSize/FixedDefs.lean) · [Aligned play](ThreeSize/AlignedGameDefs.lean) · [Mixed layouts](ThreeSize/MixedDefs.lean)

## Results

The [Challenge](Palomar/Challenge.lean) states the results in namespace `Allocation`. The [Solution](Palomar/Solution.lean) proves them from the [library](ThreeSize.lean). The [proof guide](docs/results.md) gives the formulas, proof dependencies and scope of the paper results.

| Declaration | Statement |
| --- | --- |
| `limit`, `finite` | The limit exists. For $M\ge2$, $N(M)\ge M$, $4N(M)+9\ge7M$ and $164N(M)+193\le295M$. |
| `geometric`, `gap` | For $q\ge4$ and $0\le i<j$, the lengths $q^i,2q^i,3q^i$ admit width at most $295jM/164$. At $q=180$ the predicted factor exceeds the attainable factor by at least $j/60$. |
| `alphabet`, `unbounded` | The optimal ratio converges for every finite set of lengths. For every real $d$ there is a nonempty increasing list of positive lengths whose predicted factor exceeds the true limit by more than $d$. |
| `profile`, `narrowest`, `blocking` | $2a+b+4c\le4n$ in width $n$. The minimum width for $(10,10,9)$ is 17. Every threshold has a blocking witness in the same policy. |
| `balance`, `limit` | $\rho=295/164$ exactly when every feasible profile satisfies $70a+63b+162c\le164n$. A violation constructs a better allocator. |
| `fixed`, `lists` | Fixed lists satisfy $3a+2b+6c\le6n$. Their optimum is $\lceil(11M-14)/6\rceil$ for $M\ge2$ except at $M=4$, which needs 6. A unit needs one position. |
| `alignedProfile`, `alignedGame`, `aligned` | Even adaptive aligned policies satisfy $5a+6b+12c\le12n$. The [exact aligned list width](docs/results.md#exact-rounding-for-aligned-fixed-lists) is at most one position above the adaptive optimum. |
| `alignedPeriod` | For all sufficiently large budgets the optimal adaptive aligned width satisfies $A(M+72)=A(M)+138$. |
| `mixed`, `compactWidth` | The [exact width](docs/results.md#exact-rounding-for-mixed-arenas) for lists with at most $p$ adaptive cells gives a leading factor of $11/6-\min(\lambda,1/10)/3$ for $p=\lfloor\lambda M\rfloor$. With enough cells $5H+5\le9M$ for $M\ge2$. |
| `exceptions` | If every packing within budget of the ordinary options is allowed, width $9M/5+O(1)$ requires at least $M/90-O(1)$ exceptional starts across the sizes. |
| `regional` | An explicit [width formula](docs/results.md#regional-optimum-and-the-local-hypotheses) works for every budget using independent regions of width at most 23. |
| `regionalMinimum` | The matching minimum for added guarantees follows from explicit finite exclusions. The [safety games](research/five_batches/regional.py) and [slack and split checks](research/five_batches/exact.py) verify these hypotheses outside Lean. |

**The unrestricted optimum remains open.** Separate [successive-refill certificates](docs/paper/supporting_results.pdf) raise the lower endpoint to $1{,}205{,}241/687{,}637$. The [paper results](docs/results.md#paper-arguments-and-external-checks) cover ordered arrivals, further pair batches, early releases, larger sizes, first-fit and SQLite measurements.

## Proof outline

For the lower bound the requester chooses which units survive **before** seeing the pairs. Whatever pair placements follow, a further deletion leaves enough gaps with nonzero residues modulo three to obstruct the triple refill. [Survivor argument](ThreeSize/Survivors.lean) · [Profile bound](ThreeSize/Lower.lean)

For the upper bound, each row describes a local policy. A region can decline a free placement if accepting it would prevent a later request.

| Region | Width | Unit threshold | Pair threshold | Triple threshold | Copies |
| --- | ---: | ---: | ---: | ---: | ---: |
| [D](ThreeSize/Cell.lean) | 17 | 10 | 10 | 9 | 8 |
| [J](ThreeSize/CellJ.lean) | 23 | 13 | 12 | 13 | 6 |
| [L](ThreeSize/CellL.lean) | 21 | 6 | 12 | 14 | 1 |
| Combined | **295** | **164** | **164** | **164** | |

[Local checks](ThreeSize/CellTrie.lean) verify release closure and safe insertion. [Composition](ThreeSize/Composition.lean) gives the repeating group. [Remainder plans](ThreeSize/Plans.lean) cover the other budgets. The [balancing identity](docs/optimality.md) explains the weights $70,63,162$.

The [Python allocator](docs/allocator.md) realizes the regional formula. For $M=2700$ it reserves 4855 positions. The [C11 pool](systems/README.md) implements the simpler $9/5$ policy with bounded search depth. [Short hand proof](docs/paper/by_hand.pdf)

## Prior work

[Robson (1971)](https://doi.org/10.1145/321650.321658) proved that the optimal width divided by the budget converges when the allowed lengths are $1,\ldots,h$ for fixed $h$. For $h=3$, `Allocation.limit` gives an [independent proof using equal thresholds](ThreeSize/Limit.lean). `Allocation.alphabet` [extends convergence to arbitrary finite sets of positive lengths](ThreeSize/AlphabetLimit.lean).

[Krogdahl (1973)](https://doi.org/10.1016/0020-0190%2873%2990025-2) determined the limit when each length divides the next. [Baeza-Yates (1987)](https://clei.org/proceedings_data/CLEI1987/Volumen%202/Por%20Articulo_OCR/CLEI%20XIII_1987_volumen%202_1122-1132_OCR.pdf#page=2) and [the journal paper (1990)](https://doi.org/10.1016/0306-4379%2890%2990024-J) conjectured the same equality for arbitrary lengths. The counterexample leaves the general numerical upper bound open. [Li, Leong and Quek (2004)](https://doi.org/10.1007/978-3-540-27798-9_37) report the interval $[5/3,23/12]$ for maximum size three. The [literature review](docs/prior-work.md) distinguishes peak volume from offline optimum and records what the allocator knows about departures.

## Verification

Lean and Mathlib are pinned at `v4.37.1`. From the repository root run

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
```

Run `bash scripts/verify.sh` for the external certificates, paper tables and pool tests. Use `JOBS=3 bash scripts/verify.sh --regional` to include the regional games. [Verification guide](docs/verification.md) · [Comparator](Palomar/comparator.json) · [Metadata](Palomar/formalization.yaml)

## Layout

```text
ThreeSize/  allocation games, bounds, constructions and finite certificates
Palomar/    Challenge, Solution, Comparator configuration and metadata
docs/       manuscript, figures, results, prior work and verification guide
scripts/    proof checks, certificate generators and regional allocator
research/   hand arguments, refill certificates and safety games
systems/    C11 pool, experiments and archived traces
```

[Library entry point](ThreeSize.lean) · [Repository guide](docs/layout.md)

## Credits

The-Anh Vu-Le maintains the repository. [Credits](docs/CREDITS.md)

## License

[Apache-2.0](LICENSE).
