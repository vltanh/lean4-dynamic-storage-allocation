# Proof guide and scope

The [main paper](paper/main.pdf) and its [source](paper/main.tex) distinguish the unrestricted game, ordered arrivals and policies that must tolerate every listed placement. The [companion](paper/supporting_results.pdf) treats repeated refills, local strategies and implementation costs. The [Palomar statements](../Palomar/Challenge.lean) specify the results compared against the [solution](../Palomar/Solution.lean).

## Reading the game

A zero in a [board word](../ThreeSize/Defs.lean) denotes one free position. A positive symbol denotes a whole block of that length. Thus `[0,2,0,1]` has width five and load three. A placement replaces consecutive zeros by one symbol. Reversing the placement releases that block without moving its neighbors.

A family of words in width $n$ witnesses a profile $(a,b,c)$ if it contains the empty board, permits every release and offers an insertion back into the family whenever the current load is strictly below the corresponding threshold. At budget $M$ the thresholds are $(M,M-1,M-2)$, with subtraction truncated at zero. The [least sufficient width](../ThreeSize/LimitDefs.lean) is $N(M)$. It counts payload positions. A successful strategy can collect all its reachable boards in a family, even if its choices depend on the history. Conversely an allocator can select an admissible insertion on each board.

## Unrestricted play in Lean

| Statement | Lean proof | Argument |
| --- | --- | --- |
| Survivor choice | [`survivors`](../ThreeSize/SurvivorsTable.lean) | Choose a subset of an arbitrary unit board $U$ before the pair placements. For every resulting board $X$, a further deletion leaves gap residues modulo three summing to at least $(2V(U)+V(X))/4$. The [scan](../ThreeSize/Survivors.lean) tracks the gap residues for that last deletion. |
| Profile lower bound | [`profile_lower`](../ThreeSize/Lower.lean) | Fill to the unit threshold, keep the chosen survivors, fill to the pair threshold and use the residue bound before the triple refill. Every feasible profile satisfies $2a+b+4c\le4n$. |
| Independent regions | [`Feasible.add` and `Feasible.copies`](../ThreeSize/Composition.lean) | Widths and profiles add. Below a summed threshold some region can serve the request. Every release stays within a region. |
| Minimum cell width | [`cell`](../ThreeSize/Cell.lean), [`cell_exact`](../ThreeSize/CellExact.lean) | The profile $(10,10,9)$ is feasible at width 17, the minimum allowed by the profile bound. For each size the same family contains a board blocking that size at its threshold. |
| Complementary regions | [`cellJ`](../ThreeSize/CellJ.lean), [`cellL`](../ThreeSize/CellL.lean), [`group`](../ThreeSize/Balance.lean) | Regions $J$ and $L$ of widths 23 and 21 supply $(13,12,13)$ and $(6,12,14)$. The combination $8D+6J+L$ gives $(164,164,164)$ in width 295, with $D$ the width-17 cell. |
| Finite bounds | [`le_arena`](../ThreeSize/Arena.lean), [`finite_bounds`](../ThreeSize/Finite.lean) | For $M\ge2$, $N(M)\ge M$, $4N(M)+9\ge7M$ and $164N(M)+193\le295M$. The [remainder plans](../ThreeSize/Plans.lean) combine fixed masks with [local policies](../ThreeSize/CellExtras.lean) and [width-23 witnesses](../ThreeSize/CellK.lean). Adding the repeating group preserves the saving. |
| Compact strategy | [`compact` and `Mixed.serves`](../ThreeSize/Finite.lean) | A mixed layout exists in width $n$ with $5n+4\le9M$ for $M\ge1$ and $5n+5\le9M$ for $M\ge2$. Its independent components give a family in the unrestricted game. |
| Existence of the limit | [`arena_tendsto` and `ratio_eq`](../ThreeSize/Limit.lean) | Let $D(m)$ be the minimum width for $(m,m,m)$. It is subadditive and [satisfies](../ThreeSize/Arena.lean) $N(m)\le D(m)\le N(m)+3$. Fekete's lemma gives $\rho=\lim N(m)/m=\inf_{m\ge1} D(m)/m$. |
| Unrestricted interval and equality criterion | [`limit_bounds`](../ThreeSize/Limit.lean), [`balance_exact`](../ThreeSize/Balance.lean) | $7/4\le\rho\le295/164$. Equality at the upper endpoint is equivalent to $70a+63b+162c\le164n$ for every feasible profile. A violation of excess $\delta$ yields a repeating group with thresholds $164q$ in width $295q-\delta$. |

For a finite alphabet $B$ put $K=\sum_{b\in B} b$ and $C=N_B(2K)$. Budgets $u,v$ compose to serve $m$ whenever $m+K\le u+v$. Using the reserve of budget $2K$ gives $N_B(u+v)\le N_B(u)+N_B(v)+C$. Thus $N_B+C$ is subadditive. [`alphabet_limit`](../ThreeSize/AlphabetLimit.lean) proves existence of the normalized limit, and [`unbounded_gap`](../ThreeSize/AlphabetLimit.lean) quantifies over every real discrepancy.

The extension to other lengths uses [`Handles.scale`](../ThreeSize/Scale.lean). For $d>0$ a strategy in width $n$ for sizes in $S$ and budget $\lfloor M/d\rfloor$ yields one in width $dn$ for sizes $dS$ and budget $M$. Each hole expands to $d$ holes and each live block remains indivisible. Independent arenas handle unions of size sets.

For integers $q\ge4$ and $j\ge1$, take the lengths $q^i,2q^i,3q^i$ for $0\le i<j$. The [Baeza-Yates expression](prior-work.md) on this ordered set is
$11j/6-3(j-1)/q$. [`geometric_family`](../ThreeSize/Alphabet.lean) constructs an arena of width at most $295jM/164$ for every budget. In particular, for spacing $q=180$ and any positive budget, [`geometric_gap`](../ThreeSize/Alphabet.lean) separates the proposed equality from an achievable ratio by at least $j/60$.

The [cell checker](../ThreeSize/CellTrie.lean) represents finite families by trees with shared suffixes. It checks inclusion after deletion and lower bounds the load of any board without a legal insertion. The [mask search](../scripts/cell_tries.py) reconstructs the witnesses. The proof uses the displayed trees directly. The hand argument in [Section 5](paper/sections/cell.tex) counts unavailable unit marks and classifies cheap obstructions for larger requests.

## Placement restrictions in Lean

Each digit of a [fixed mask](../ThreeSize/FixedDefs.lean) sums bits $1,2,4$ for permitted starts of the corresponding sizes. A packing blocks size $k$ when every listed interval of length $k$ meets an occupied position. Let $d_k$ be its least possible blocking load. A threshold is safe when every blocking packing costs at least that threshold. Every choice of a free listed start must work.

| Statement | Lean proof | Argument |
| --- | --- | --- |
| Blocking criterion | [`Fixed.game_iff`](../ThreeSize/FixedGame.lean) | Expand words into physical occupancy vectors and reconstruct listed words from those vectors. A free listed interval gives exactly the required insertion. |
| Fixed-list inequality | [`Fixed.weighted`](../ThreeSize/FixedInequality.lean) | $3d_1+2d_2+6d_3\le6n$. The [blocking recurrence](../ThreeSize/FixedScan.lean) tracks incoming blocks and deadlines. A suffix potential bounds the pair and triple costs simultaneously. |
| Fixed-list optimum | [`Fixed.optimal`](../ThreeSize/Fixed.lean) | $F(M)=\lceil(11M-14)/6\rceil$ for positive budgets except $F(1)=1$ and $F(4)=6$. A middle unit at width five blocks every triple. Without it, the second and fourth positions must admit units which together block every pair. [Checked masks](../ThreeSize/FixedCheck.lean) cover the initial budgets, and a width-33 period raises all thresholds by 18. |
| Mixed optimum | [`Mixed.lower`](../ThreeSize/MixedLower.lean), [`mixed_optimal`](../ThreeSize/MixedUpper.lean) | For at most $p$ copies of the width-17 cell and a fixed mask on the remaining positions, the exact width is the rounded weighted bound plus the correction below. [Near equality](../ThreeSize/Rounding.lean) restricts the residual mask. Finite layouts and repeating groups attain the bound. |
| Adaptive global alignment | [`aligned_profile` and `aligned_game`](../ThreeSize/AlignedGame.lean) | Cut at multiples of six. In each piece select unit survivors, allow every pair refill, delete again and allow every triple refill. The [local argument](prior-work.md#allowing-the-aligned-allocator-to-adapt) gives $5a+6b+12c\le12n$ even if responses depend on other pieces. Adaptive aligned play saves at most one position over aligned lists. |
| Aligned fixed lists | [`Fixed.aligned_weighted` and `Fixed.aligned_bounds`](../ThreeSize/Aligned.lean) | When every start is a multiple of its length, cuts at multiples of six give $5d_1+6d_2+12d_3\le12n$. The width-138 period supplies equal thresholds 72. The resulting leading factor is $23/12$. |
| Exceptional placements | [`Fixed.exceptions` and `Fixed.exceptions_profile`](../ThreeSize/FixedExceptions.lean) | Suppose every packing of offered starts outside the [exception sets](../ThreeSize/FixedExceptionDefs.lean) and within budget belongs to the safe family. Write $e_k$ for the number of exceptional size-$k$ starts. Each insertion after blocking the ordinary mask consumes a distinct exception. Thus $11M\le6n+3e_1+4e_2+18e_3+14$. |

### Exact rounding for aligned fixed lists

For $M\ge2$ put $w=\lceil(23M-30)/12\rceil$, $s=12w+30-23M$ and let $t$ be entry $w\bmod6$ of $(0,7,8,0,1,8)$, indexed from zero. The final partial cell accounts for at least $t$ of the slack. By [`Fixed.aligned_slack`](../ThreeSize/Aligned.lean) any further loss is at least three. [`Fixed.aligned_optimal`](../ThreeSize/AlignedOptimal.lean) attains $w$ if $s=t$ or $s\ge t+3$, and proves the exact optimum $w+1$ otherwise. At $M=1$ one position suffices.

### Eventual periodicity for adaptive alignment

Write $A(M)$ for the adaptive aligned optimum. Prepending a width-138 group preserves alignment and adds 72 to each threshold. Thus $A(M+72)\le A(M)+138$ for $M\ge2$. The nonnegative integer slack $12A(M)+30-23M$ cannot increase along a residue class modulo 72. Each class reaches its least slack. [`aligned_eventual`](../ThreeSize/AlignedPeriod.lean) gives a common threshold beyond which $A(M+72)=A(M)+138$. A saving over aligned fixed lists persists at every later budget of the same residue. The proof leaves open whether any saving occurs.

### Exact rounding for mixed arenas

The [mixed model](../ThreeSize/MixedDefs.lean) adds independent guarantees and excludes starts crossing component boundaries. [`Mixed.game_iff`](../ThreeSize/MixedGame.lean) identifies this test with safety for every legal combination of cell and list placements. Each physical cut is unique, so a placement changes exactly one component. Local blocking boards can be concatenated to force each required threshold on the remaining list.

For $M\ge1$ put

$$
L_p(M)=\max\left\{\left\lceil\frac{11M-14-2p}{6}\right\rceil,
\left\lceil\frac{18M-23}{10}\right\rceil\right\}.
$$

The exact width $H_p(M)$ is $L_p(M)+1$ in the following cases and $L_p(M)$ otherwise.

| Budget | Cap condition |
| --- | --- |
| $M=1$ | Any $p$ |
| $M\equiv4\pmod{10}$ | $M\le10p+4$ |
| $M\equiv9\pmod{10}$ | $M<10p$ |
| $M\equiv25\pmod{30}$ | $M\le10p+5$ |

Dividing by $M$ with $p=\lfloor\lambda M\rfloor$ gives the leading factor $11/6-\min\{\lambda,1/10\}/3$. A policy coordinating choices across regions may have a different global guarantee.

### Regional optimum and the local hypotheses

The [regional model](../ThreeSize/RegionalDefs.lean) restricts each region to width at most 23 and adds its guaranteed thresholds. A board-wide strategy can coordinate distant placements, so its optimum need not coincide with the regional one.

For $M\ge0$, let $w=\max\{0,\lceil(295M-387)/164\rceil\}$ and $s=164w+387-295M$. The [regional width](../ThreeSize/RegionalDefs.lean) is $w+1$ if $M\in\{1,4,19\}$ or $s\in\{1,2,3,4,8,9\}$, and $w$ otherwise. [`regional_upper`](../ThreeSize/Finite.lean) proves this width sufficient at every budget. For $M\ge20$, increasing the budget by 164 adds 295 positions.

The matching lower bound [`regional_optimal`](../ThreeSize/Finite.lean) is **conditional** on finite exclusions.

| Hypothesis | Role in the lower bound |
| --- | --- |
| In width $n\le23$, every feasible profile has slack $164n-70a-63b-162c$ equal to $0,5,6,7$ or at least 10. | [`Regional.slack`](../ThreeSize/Regional.lean) adds the slacks. The aggregate must meet the same condition. |
| No feasible profiles in widths $n$ and $32-n$, for $9\le n\le23$, sum to $(19,18,17)$. | [`Regional.cut`](../ThreeSize/Regional.lean) partitions a width-32 layout into such regions. Their guarantees can be reduced to sum to the budget-19 requirements. |

At $M=4$ the [width-five obstruction](../ThreeSize/Four.lean) holds even without a partition. At $M=1$ a unit needs one position. The finite exclusions enter only the regional lower bound. They play no role in the unrestricted bounds or in the construction.

## Paper arguments and external checks

The [verification guide](verification.md) gives the replay commands. The following results rely on paper arguments, separate certificate checkers or measurements. In particular the stronger unrestricted lower bound uses successive pair refills beyond the Lean survivor proof.

| Result | Scope and evidence |
| --- | --- |
| Ordered stages | With arrivals nondecreasing and earlier sizes fixed during each stage, $\max\{M,M+\lceil(3M-1)/4\rceil-2\}\le B(M)\le\lfloor7M/4\rfloor+1$. [Reusable pair plans](../research/hand_proof/staged.py) and the [splice tables](paper/appendices/tables.tex) give the upper bound. [Section 3](paper/sections/staged.tex) gives offline equality with the peak, a prefix bound $7M/4+4\sqrt M+5$ without a forecast and a reserve of $R+3$ for early releases of total volume at most $R$. |
| Pair batches separated by releases | Arrivals in batches $1,2,2,3$ force $275H\ge482M-627$ and fit offline in the peak. The [certificate](../research/four_batches/verify.py) proves the numerical inequality. [Periodic words](../research/four_batches/periods.py) make the scalar test asymptotically sharp. |
| Further pair refill | Batches $1,2,2,2,3$ force $2{,}750{,}548H\ge4{,}820{,}964M-6{,}271{,}287$ for $M\ge2$. The [edge slack check](../research/five_batches/check_g.py) and [nested response check](../research/five_batches/check_k.cpp) imply $\rho\ge1{,}205{,}241/687{,}637$. |
| Early releases during pairs | With at most $\lfloor\alpha M\rfloor$ unit releases during pairs and earlier blocks held throughout triples, the refill argument yields a lower factor $\max\{7/4,(363+119\alpha)/275\}$ for $0\le\alpha\le1$. The [upper factor](paper/sections/outlook.tex) is at most $\min\{7/4+\alpha,295/164\}$. |
| Larger size ranges | For $D=2^k$ and maximum length $h\ge3D$, the [weighted marker argument](paper/appendices/extensions.tex) gives leading coefficient $7/4+k/2-\varepsilon$, with $\varepsilon=0$ for $k\le4$ and $5/256$ otherwise. [Weighted tables](../research/hand_proof/weighted.py) and an [independent checker](../research/hand_proof/independent.py) verify the survivor step on nested grids. |
| Regional exclusions | For independent regions of widths at most 23 with added guarantees, the [safety-game search](../research/five_batches/regional.py) excludes profiles violating the weighted inequality. This gives optimal factor $295/164$ in that class and exact width $57+295q$ at $M=33+164q$. The [rounding tests](../research/five_batches/exact.py) rule out missing positive slacks and complementary budget-19 profiles, giving the [general formula](#regional-optimum-and-the-local-hypotheses). |
| Compact implementation | For $M=54t$ with $t\ge1$, the [first-fit trace](paper/sections/compose.tex) reaches width $102t$. On the measured ABI, the [C pool](../systems/README.md) uses fewer bytes including its control data than first-fit payload on the constructed witnesses for $256\le M\le122{,}910$ and granules of at least 64 bytes. [Pool tests](../systems/check.sh) include bounded-volume transitions and archived traces. |
| Application measurements | On the recorded SQLite workloads first-fit used only the peak. The overlay was about 16% slower on the prepared-statement workload by ratio of medians. The [archived data](../systems/results/measurements.json) describe those workloads and hardware. |

The [short hand proof](paper/by_hand.pdf), [weighted construction](paper/allocation_hand_proof.pdf), [four-batch analysis](paper/allocation_four_batches.pdf) and [five-batch analysis](paper/allocation_five_batches.pdf) give additional details on their respective arguments.
