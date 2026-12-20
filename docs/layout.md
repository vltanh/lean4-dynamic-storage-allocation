# Repository guide

Start with the [manuscript](paper/main.pdf) for the mathematics, the [result map](results.md) for proof scope or the [allocator](allocator.md) for a working placement policy. The [prior work](prior-work.md) compares the games and traces the equality conjecture to its original statements.

## Lean library

[ThreeSize.lean](../ThreeSize.lean) imports the public results. The [Challenge](../Palomar/Challenge.lean) can be read independently of the proofs. The [Solution](../Palomar/Solution.lean) uses the same public names for the corresponding propositions. These modules are separate Lake targets because each contains the same declarations.

| Topic | Definitions and proofs |
| --- | --- |
| Game and limit | [Board words](../ThreeSize/Defs.lean), [composition](../ThreeSize/Composition.lean), [least widths](../ThreeSize/Arena.lean), [subadditivity](../ThreeSize/Limit.lean) |
| Arbitrary lengths | [Scaling and unions](../ThreeSize/Scale.lean), [geometric examples](../ThreeSize/Alphabet.lean), [limiting gap](../ThreeSize/AlphabetLimit.lean) |
| Adversary | [Residue scan](../ThreeSize/Survivors.lean), [survivor choices](../ThreeSize/SurvivorsTable.lean), [profile inequality](../ThreeSize/Lower.lean), [budget four](../ThreeSize/Four.lean) |
| Cells | [Language checker](../ThreeSize/CellTrie.lean), [D](../ThreeSize/Cell.lean), [blocking witnesses](../ThreeSize/CellExact.lean), [J](../ThreeSize/CellJ.lean), [L](../ThreeSize/CellL.lean), [K and B](../ThreeSize/CellK.lean), [other policies](../ThreeSize/CellExtras.lean) |
| Equal thresholds and regional widths | [Balancing](../ThreeSize/Balance.lean), [local slack and splitting](../ThreeSize/Regional.lean), [base plans](../ThreeSize/Plans.lean), [finite bounds](../ThreeSize/Finite.lean) |
| Fixed options | [Packings](../ThreeSize/FixedPacking.lean), [board semantics](../ThreeSize/FixedGame.lean), [blocking scan](../ThreeSize/FixedScan.lean), [inequality](../ThreeSize/FixedInequality.lean), [optimum](../ThreeSize/Fixed.lean), [exceptions](../ThreeSize/FixedExceptions.lean) |
| Alignment | [Adaptive lower bound](../ThreeSize/AlignedGame.lean), [local list costs](../ThreeSize/Aligned.lean), [optimal lists](../ThreeSize/AlignedOptimal.lean), [adaptive period](../ThreeSize/AlignedPeriod.lean) |
| Mixtures | [Rounding certificate](../ThreeSize/RoundingCheck.lean), [obstructions](../ThreeSize/Rounding.lean), [lower bound](../ThreeSize/MixedLower.lean), [constructions](../ThreeSize/MixedUpper.lean), [game equivalence](../ThreeSize/MixedGame.lean) |

## Reproduction

[Verification](verification.md) separates the Lean checks from the external computations. [Scripts](../scripts/) contain the axiom audit, certificate generators and tests. The [paper directory](paper/) contains the PDFs, LaTeX sources and table checks. The [hand arguments](../research/hand_proof/), [four-batch game](../research/four_batches/) and [five-batch game](../research/five_batches/) have independent replay instructions. [Systems](../systems/) contains the C pool and workload data.

[Comparator configuration](../Palomar/comparator.json) · [Formalization metadata](../Palomar/formalization.yaml) · [Credits](CREDITS.md)
