# Prior work on online storage allocation

For a finite set $B$ of positive integer lengths, write $N_B(M)$ for the
least width sufficient for every sequence of peak live volume at most
$M$. The allocator knows $M$. It must return consecutive integer
addresses immediately and leave each live block in place. The requester
can observe those addresses before deciding what to release. Write
$S(B)=\lim_{M\to\infty}N_B(M)/M$ and $\rho=S(\{1,2,3\})$.

## The conjecture for arbitrary sets of lengths

[Krogdahl, *Information Processing Letters* (1973)](https://doi.org/10.1016/0020-0190%2873%2990025-2)
determined the limit for $B=\{b_1<\cdots<b_r\}$ when each $b_i$ divides
$b_{i+1}$. In this case

$$
S(B)=1+\sum_{i=2}^r\left(1-\frac{b_{i-1}}{b_i}\right).
$$

In particular $S(\{1,h\})=2-1/h$. The proof uses nested grids. A grid
selecting every third position cannot be a subgrid of one selecting
every second position.

Baeza-Yates proposed the right side as an upper bound for arbitrary
integer lengths and conjectured equality immediately after Theorem 2.1.
See the [CLEI paper (1987), p. 1123](https://clei.org/proceedings_data/CLEI1987/Volumen%202/Por%20Articulo_OCR/CLEI%20XIII_1987_volumen%202_1122-1132_OCR.pdf#page=2)
and the [journal article in *Information Systems* (1990), p. 516](https://doi.org/10.1016/0306-4379%2890%2990024-J).
The [manuscript](paper/main.pdf) gives a counterexample. For
$B=\{1,2,3\}$ the formula predicts $1+1/2+1/3=11/6$. A region of width
17 can serve a unit, pair or triple at loads strictly below 10, 10 or 9,
respectively. Put three such regions beside a dedicated triple. The
thresholds add to 30 for each length in width 54, so repetition gives

$$
\rho\le\frac{54}{30}=\frac95<\frac{11}{6}.
$$

Thus the **equality conjecture is false**. The conjectured value is the
exact leading factor under a different quantifier. If the allocator
publishes lists of starts and every free listed choice must work,
the optimum is $11/6$. The numerical upper bound for this set of sizes
holds even with that restriction. The proof for this alphabet leaves
the proposed upper bound for general $B$ undecided.

The [geometric construction](../ThreeSize/Alphabet.lean) makes the
gap unbounded. For $q\ge4$ take lengths $q^i,2q^i,3q^i$ for
$0\le i<j$. The proposed value is $11j/6-3(j-1)/q$. An independent
arena at each scale uses the unrestricted bound $295/164$ on the
width ratio, rescaled by $q^i$ for a budget of $\lfloor M/q^i\rfloor$.
Thus $S(B)\le295j/164$. At $q=180$ the gap is at least $j/60$.

### Where the aligned construction fails

The journal article gives an explicit prescription for $\{1,2,3\}$.
The pieces have widths $M,M/2,M/3$. Units use the first piece, pairs
use the first or second, and triples can use any piece. Each start
is a multiple of its block length relative to its piece. One pair at
offset 2 intersects both aligned triples in a six-position interval.
Consequently, counting a different blocking pair for every obstructed
triple can overestimate the live volume.

The following trace forces failure regardless of tie-breaking. Take
$M=36q$ with $q\ge1$. Offsets in the table start at zero in each
successive group of six positions.

| Requests and releases | Forced consequence | Live volume |
| --- | --- | --- |
| Request $M$ units, then keep offsets 1, 2 and 4. | Every aligned pair in the first piece is blocked. | $M/2$ |
| Request $M/4$ pairs. | The second piece fills completely. | $M$ |
| Keep just units 1 and 4 in each group of the first piece and the pair starting at 2 in each group of the second. | No aligned triple fits in either piece. | $M/2$ |
| Request $M/9$ triples. | The last piece fills completely. | $5M/6$ |

One more triple is legal since $5M/6+3\le M$. Every permissible
start is blocked. This example concerns the aligned pieces in
Section 2 of the journal article. The empirical file allocation
policy in its Section 3 uses different options.

## What alignment costs on fixed lists

The following argument for the aligned variant belongs to this paper.
It explains the role of $23/12$ in the comparison below. Give each size
$k$ a list of starts divisible by $k$, with every listed choice safe.
Write $d_k$ for the least volume of a disjoint packing of listed
blocks meeting every listed interval of size $k$. In width $H$,

$$
5d_1+6d_2+12d_3\le 12H.
$$

Cut at multiples of six. No listed block crosses a cut, so blocking
costs add. Consider a full cell and put $u=d_1$, the number of listed
unit starts.

* If the middle pair is listed, $d_3\le2$. A listed pair can be blocked
  at cost one if either position offers a unit, and at cost two otherwise.
  The pair slots are disjoint, so $2d_2+u\le12$. Thus the weighted
  cost is at most $2u+36+24\le72$.
* Otherwise cut the cell in half. In a half with no marked units the
  pair and triple costs are bounded by $(0,3)$ or $(2,2)$, according to
  whether the pair is absent or present. A half with a marked unit has
  $d_3\le1$ and $d_2\le2$. If all its units are marked, $d_2\le1$.
  The weighted cost in each half is at most 36.

For a final piece of width at most three the same half-cell argument
applies, using $d_3=0$ at widths below three. At width four or five,
only the first triple can occur. If any of its positions offers a unit,
$d_3\le1$. The first four positions contribute at most 32 to
$5d_1+6d_2$, by the pair-slot estimate. Otherwise those positions
contribute at most 24 since only the fourth can offer a unit, and a
listed middle pair gives $d_3\le2$. Without a middle pair the pieces
split at three. A fifth position costs at most five in the inequality.

For peak $M$ each $d_k$ must be at least $M-k+1$. The bound gives
$12H\ge23M-30$. For the reverse bound, round $M$ up to a multiple of
72 and use the following independent cells of width six.

| Listed starts | Guaranteed $(d_1,d_2,d_3)$ | Copies |
| --- | --- | --- |
| All aligned starts | $(6,3,2)$ | $M/6$ |
| Pairs at 0 and 4, triples at 0 and 3 | $(0,4,4)$ | $M/8$ |
| Triples at 0 and 3 | $(0,0,6)$ | $M/36$ |

The thresholds sum to $M$ for each length. The total width is
$23M/12$, so the limiting factor for aligned fixed lists is exactly
$23/12$.

### Exact finite widths for aligned fixed lists

For $M\ge2$ put

$$
w=\left\lceil\frac{23M-30}{12}\right\rceil,\qquad
s=12w+30-23M,\qquad t=(0,7,8,0,1,8)_{w\bmod6},
$$

indexing the tuple from zero. The optimum is $w$ when $s=t$ or
$s\ge t+3$, and $w+1$ otherwise. The empty arena serves budget zero.
A single position is necessary and sufficient at budget one.

The [local calculation](../ThreeSize/Aligned.lean) enumerates subsets
of the aligned starts in a piece of length $r\le6$. For each subset it
computes blocking loads by scanning from the right. The local slack
$12r-5d_1-6d_2-12d_3$ equals the tuple entry at $r\bmod6$ or exceeds
it by at least three. Full cells have entry zero. Adding the pieces
preserves this gap, and lowering any guaranteed threshold by a positive
integer adds at least five to the slack. This gives the test for width
$w$.

The [construction](../ThreeSize/AlignedOptimal.lean) gives explicit
lists for budgets through 73 and checks the thresholds on each one.
Increasing $M\ge2$ by 72 increases $w$ by 138 and preserves both $s$
and $t$. Prepending the width-138 group from the table supplies the
extra 72 units of every threshold and preserves alignment.

### Allowing the aligned allocator to adapt

The same factor $23/12$ is optimal even if the allocator can choose
any aligned start using the entire history. The survivor argument
permits arbitrary coordination across cells. Cut at every multiple
of six. In each piece of width $r$, let
$u$ be the initial unit load. Select unit survivors before the pair
arrivals. After observing the resulting load $v$ and placements,
delete again. If $z$ is the load after any subsequent triple arrivals,
the selections can ensure

$$
5u+6v\le12W,\qquad W=r-z.
$$

First consider a full cell. Its pair slots start at 0, 2 and 4.
At the second deletion, if the middle
pair is present, keep only that pair. It obstructs both triples,
so $W=4$. Otherwise keep the cheapest blocker in each half, if
there is one. A half then contributes at least two to $W$ for a unit,
one for a pair alone, and zero when empty.

* If both halves initially have units, keep one in each occupied
  pair slot, choosing them so both halves retain a unit. This is
  possible unless the only units are at 2 and 3, in which case keep
  both. In all cases $W\ge4$. With $d$ occupied pair slots, the
  ordinary choice gives $u\le2d$ and $v\le6-d$, so
  $5u+6v\le36+4d\le48$. The exceptional choice gives at most
  $10+36=46$.
* If just one half has units, keep one on its outer pair slot if
  possible, otherwise its only unit. With a middle pair,
  $5u+6v\le15+30\le48$. Without it, a pair in the other half adds
  12 to the left side and at least 12 to the right. In the occupied
  half a pair can occur only when $u=1$. Its contribution with the
  unit is then $5+18=23$, and without a pair it is at most
  $15+6=21$. Both are at most $12\cdot2$.
* If neither half has units, the outer pairs each contribute 12 to
  the left side. With a middle pair the whole left side is at most
  36. Without one each outer pair wastes at least one position.

For $r\le2$, release everything before triples. Then $W=r$ and
$5u+6v\le11r$. At $r=3$ use the single-half rule, keeping a pair
before triples if the piece held no units and a pair arrived.
At $r=4,5$ apply it to the first three positions.
Keep a unit at 3 if present, release any unit at 4, and remove every
block meeting the tail before triples. The contribution of position
3 to $5u+6v$ is at most 11 if initially occupied. If empty, allow
12 for a possible pair at 2. Position 4 adds at most five. Each
tail position contributes 12 on the right.

The [Lean proof](../ThreeSize/AlignedGame.lean) checks the local
inequality by enumerating unit words, survivor choices, pair refills,
deletions and triple refills. It proves that all aligned refills
split at the cuts. Fill to thresholds $a,b,c$ in that order, using
the two deletions between fills. Summing the inequality gives
$5a+6b+12c\le12H$ for every adaptive aligned strategy. Thus at peak
$M$ even an adaptive allocator can save at most one position relative
to the optimum aligned fixed lists.

## The historical benchmarks

| Source | Result and its scope |
| --- | --- |
| [Robson, *Journal of the ACM* (1971), pp. 416–418](https://doi.org/10.1145/321650.321658) | Credits R. L. Graham with the allocation game. Establishes the fixed-maximum-size limit and gives $N_{\{1,2\}}(M)=\lfloor(3M-1)/2\rfloor$. |
| [Robson, *Journal of the ACM* (1974), pp. 491–499](https://doi.org/10.1145/321832.321846) | For powers of two through $2^j$ dividing $M$, the exact width is $M(1+j/2)-2^j+1$. The paper also treats a common threshold on load before an arrival and distinguishes arbitrary legal choices from a specific selection rule. |
| [Woodall, *American Mathematical Monthly* (1974)](https://doi.org/10.2307/2319522) | Bounds the required width in terms of the longest to shortest length ratio. The [author's abstract](https://www.maths.nottingham.ac.uk/plp/pmadw/abstracts.html) gives both logarithmic estimates. |
| [Li, Leong and Quek, COCOON (2004), Theorem 3](https://doi.org/10.1007/978-3-540-27798-9_37) | Summarizes the online bounds $5/3\le N(3)\le23/12$, where their $N(3)$ is a limiting ratio with maximum block size three. Their Theorem 7 gives an **offline** bound of $1.7M+13$. |

The [text of Theorem 3](https://www.researchgate.net/publication/221426830_New_Approximation_Algorithms_for_Some_Dynamic_Storage_Allocation_Problems)
groups earlier references together. The publication data given there
for Luby, Naor and Orda differ from the [journal record](https://doi.org/10.1137/S089548019325647X).
The interval is cited as a reported benchmark, with priority for the
endpoints left open. Both endpoints follow under the present rules.
The lower one follows by restricting requests to lengths 1 and 3.
The aligned construction above gives the upper one.

The manuscript gives $7/4\le\rho\le9/5$ by hand. The lower endpoint
is exact when sizes arrive in stages and smaller blocks cannot depart
during a later stage. The [computational companion](paper/supporting_results.pdf)
uses additional releases between pair batches and finite strategies to
obtain $1205241/687637\le\rho\le295/164$ in arbitrary order. The
exact unrestricted value remains open.

## Which comparisons transfer

**First-fit.** [Robson, *The Computer Journal* (1977)](https://doi.org/10.1093/comjnl/20.3.242)
analyzed first-fit and best-fit as the size range grows.
[Luby, Naor and Orda, *SIAM Journal on Discrete Mathematics* (1996)](https://doi.org/10.1137/S089548019325647X)
incorporated the maximum number of concurrent requests and proved
matching order bounds for deterministic policies. [Hasan et al.,
*IEEE Transactions on Computers* (2010), Section 5](https://doi.org/10.1109/TC.2009.154)
studied adversarial patterns for address-ordered first-fit with
requests up to the entire live budget. For lengths at most three,
the manuscript gives a trace with width $102t$ at peak $54t$. Its
ratio $17/9$ is a lower bound for that rule alone.

**Lifetimes.** [Naor, Orda and Petruschka, *Discrete Applied
Mathematics* (2000)](https://doi.org/10.1016/S0166-218X%2899%2900175-4)
give guarantees in terms of the duration range and the number of
distinct simultaneous durations when each departure is announced
on arrival. [Kalyanasundaram and Pruhs, *Journal of Scheduling*
(2000)](https://onlinelibrary.wiley.com/doi/abs/10.1002/1099-1425%28200009/10%293%3A5%3C289%3A%3AAID-JOS49%3E3.0.CO%3B2-P)
give lower bounds even against oblivious request sequences in that
model. [Wu et al., *Theoretical Computer Science* (2012), Section 2](https://doi.org/10.1016/j.tcs.2011.11.005)
use “3-DSA” for a bound on **lifetime**, and study online guarantees
when later arrivals have no earlier deadlines. The survivor strategy
here relies on choosing releases after seeing the placements.

**Offline packing.** When all lifetimes are given, each request is a
rectangle with a fixed time interval and a freely chosen base address.
[Buchsbaum et al., *SIAM Journal on Computing* (2004)](https://doi.org/10.1137/S0097539703423941)
prove that for maximum length $h$ and actual peak $M$,

$$
M\le\mathrm{OPT}\le M\left(1+O((h/M)^{1/7})\right).
$$

For $h=3$ the error is sublinear uniformly over traces. A shorter trace
can reach peak $M$ by releasing everything and requesting $M$ units,
without decreasing the greatest address used. Thus the limiting
competitive ratio against offline optimum on exact-peak traces agrees
with $\rho$ when the online allocator knows $M$.
[Jansen, Hexagon preprint (17 December 2026)](https://hexagonmath.org/2612.03535v1)
claims an offline approximation scheme and relative error
$O(x^{1/4}\sqrt{\log(2/x)})$ above load for $x=h/M$. The published
estimate suffices for this comparison.

**Moving and splitting.** [Bender et al., *ACM Transactions on
Algorithms* (2017)](https://doi.org/10.1145/3070693) allow live
blocks to move and charge for that movement. [Bender et al., arXiv
preprint (August 2026), Table 1 and Corollary 4.4](https://arxiv.org/pdf/2608.28462#page=5)
claim a logarithmic lower bound even for randomized contiguous
allocation when the size range grows. For a fixed aggregate fragment
factor of at least two, they claim doubly logarithmic overhead when
only an upper bound on peak volume is given. Their exact-peak variant
with aggregate splitting admits constant overhead. The model here
requires a single contiguous interval throughout each lifetime.

**Implementation.** [Wilson et al., IWMM (1995)](https://doi.org/10.1007/3-540-60368-9_19)
separate placement policy from the mechanism used to find space.
[Masmano et al., *Software: Practice and Experience* (2008)](https://doi.org/10.1002/spe.858)
describe bounded-time allocation using size classes and bitmaps.
[Lamprakos et al., ISMM (2023)](https://doi.org/10.1145/3591195.3595279)
evaluate allocation policies on application workloads. The
[pool experiments](../systems/README.md) likewise distinguish payload
capacity, metadata and observed performance. A guaranteed width alone
does not predict the time or memory used on a particular workload.

## Search scope

The literature search on 19 December 2026 followed references and
citations in [Semantic Scholar](https://www.semanticscholar.org/paper/b814b842f31e20e569a19e25732404cf893d5d20),
[OpenCitations](https://opencitations.net/) and publisher records,
with title, author and formula searches on the web and in
[arXiv](https://arxiv.org/). It covered arbitrary sets of lengths,
restricted block sizes, fragmentation, duration notification and
first-fit. The comparison prioritizes the same game and results
that explain a difference in assumptions. No independent resolution
of the Baeza-Yates equality conjecture or exact determination of
$\rho$ surfaced in these searches.

Searches of [Palomar](https://palomar-registry.org/?q=storage%20allocation),
[GitHub](https://github.com/search?q=%22dynamic+storage+allocation%22+language%3ALean&type=repositories),
[Lean Zulip](https://leanprover.zulipchat.com/),
[Mathlib](https://github.com/leanprover-community/mathlib4) and
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
found no earlier formalization of the three-size bounds or the
conjecture. These search results do not establish priority.
