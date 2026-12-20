# One inequality is equivalent to unrestricted optimality

Write $x=(a,b,c)^T$ for a region's nonnegative integer guarantees. The region must answer a unit, a pair or a triple whenever its volume **before** insertion is strictly below the corresponding threshold. It must allow every whole-block release. Its width is $n$. A policy may use its full history.

**Theorem.** Given the three verified regions below, the unrestricted limiting ratio equals $295/164$ if and only if every feasible region of every width satisfies

$$
70a+63b+162c \le 164n. \tag{1}
$$

The [regional search](../research/five_batches/README.md) covers widths through 23. The quantifier over all widths is open.

## Why the upper bound works

| Region | Width | Unit | Pair | Triple | Copies |
| --- | ---: | ---: | ---: | ---: | ---: |
| [D](../research/five_batches/D.dag) | 17 | 10 | 10 | 9 | 8 |
| [J](../research/five_batches/J.dag) | 23 | 13 | 12 | 13 | 6 |
| [L](../research/five_batches/L.dag) | 21 | 6 | 12 | 14 | 1 |
| Combined | 295 | 164 | 164 | 164 | 15 |

Thresholds add. If the total volume is below the sum of the relevant thresholds, some region has volume below its own threshold. Insert there and return each released block to its region. Each row satisfies (1) with equality.

Let $D(m)$ denote the minimum width for equal thresholds $m$. Composition gives subadditivity. Since $D(M-2)\le N(M)\le D(M)$ for $M\ge3$, the ordinary ratio has the same limit as $D(m)/m$. Repeating the table gives $\rho\le295/164$.

If (1) holds universally, use the entire arena as one region with thresholds $(M,M-1,M-2)$. This gives $164N(M)\ge295M-387$ and proves the matching lower bound in the limit.

## A violation would construct a better allocator

Let $A$ have the threshold columns D, J and L. Let $d=(17,23,21)$ be the width row, $w=(70,63,162)$, $g=(8,6,1)^T$ and $e=(1,1,1)^T$. Direct multiplication with the matrix

$$
B=\begin{pmatrix}
-12 & 104 & -84 \\
32 & -86 & 60 \\
-22 & 13 & 10
\end{pmatrix}
$$

gives $Ag=164e$, $dg=295$, $AB=164I$ and $dB=w$.

Suppose a feasible profile $x$ violates (1) by $\delta=wx-164n>0$. Choose a positive integer $q$ large enough that $z=qg-Bx$ has nonnegative entries. This is possible since all three entries of $g$ are positive.

Combine 164 copies of the violating region with the numbers of D, J and L specified by $z$. The resulting thresholds and width are

$$
164x+Az=164qe,\qquad 164n+dz=295q-\delta.
$$

Repeating this group yields $\rho\le(295q-\delta)/(164q)<295/164$. This proves the converse. The [arithmetic helper](../research/five_batches/balance.py) computes the copy counts given a profile. Its caller must establish feasibility separately.

## Consequence within the checked class

For any collection of independent regions of width at most 23 that covers the ordinary thresholds **by adding guarantees**, summing (1) gives $164H\ge295M-387$. At $M=33+164k$, one J and two D regions followed by $k$ full groups attain this lower bound exactly with width $57+295k$. Larger regions or policies that share resources across boundaries are outside that classification.

For general budgets put $w=\max(0,\lceil(295M-387)/164\rceil)$ and $s=164w+387-295M$. The regional minimum exceeds $w$ by one exactly when $M\in\{1,4,19\}$ or $s\in\{1,2,3,4,8,9\}$. [Theorem 9.4](paper/sections/sharp.tex) gives the addition and splitting argument. The [construction](../ThreeSize/Finite.lean) is unconditional. The [exclusion hypotheses](results.md#regional-optimum-and-the-local-hypotheses) are checked by external safety games.
