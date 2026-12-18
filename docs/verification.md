# Verification guide

Start in the repository root with `bash verify.sh`. The checks use Python assertions, exact integer arithmetic and finite-state certificates. The default run verifies the two unrestricted bounds without the separate exclusion search for the regional optimum. The latter is a computer-assisted exhaustion.

## Checking the compact policy by hand

Section 5 of the [main paper](../papers/three_sizes.pdf) proves the compact policy. The [shorter hand proof](../papers/by_hand.pdf) lists the ten unit marks, pair and triple starts and every forbidden combination on page 2. For units the seven other positions pay for marks excluded by the rules. For pairs the proof forces occupancy in two end intervals and the central six positions. For triples it derives the cheapest ways to hit successive intervals and rules out each affordable completion. This replaces exhaustive state checking for the mathematical guarantee of the width-17 cell. Section 6 of the main paper and Section 3 of the short proof share the finite remainder layouts. The implementation checks below cover the specific C layouts, bit encodings, API and replay behavior.

## What each check establishes

| Question | Entry point | What to inspect |
| --- | --- | --- |
| Why does a third size matter? | [lower.py](../research/hand_proof/lower.py) | The survivor table in Section 3.2 of the manuscript supplies a deletion choice before the pair positions are known. |
| Can the staged allocator match the bound? | [staged.py](../research/hand_proof/staged.py) | The plan selects reusable pairs against all possible later deletions. |
| What changes for larger sizes? | [weighted.py](../research/hand_proof/weighted.py), [independent.py](../research/hand_proof/independent.py) | The two verifiers check the weighted tables. The latter also compares small boards with explicit enumeration. |
| What is lost by fixing every permitted start? | [fixed.py](../research/hand_proof/fixed.py), [arbitrary.py](../research/hand_proof/arbitrary.py) | The fixed-choice and adaptive proofs have different quantifiers. |
| Can the adversary exploit one more pair batch? | [verify.py](../research/four_batches/verify.py), [periods.py](../research/four_batches/periods.py) | The certificate proves the four-batch inequality. The periodic examples show its limit as a numerical test. |
| How does the next response change the lower bound? | [check_g.py](../research/five_batches/check_g.py), [check_k.cpp](../research/five_batches/check_k.cpp) | The first checker derives edge slack and verifies switch charges. The second checks the nested response inequalities on the specified graph. |
| Does the unrestricted allocator survive arbitrary releases? | [check_upper.py](../research/five_batches/check_upper.py) | For every region, check the empty board, closure under all deletions and a safe insertion below each threshold. Check all finite tails and repeating groups. |
| Is the remaining inequality necessary as well as sufficient? | [balance.py](../research/five_batches/balance.py) | The identities convert any feasible violation into a strict improvement. They do not assert the existence of a violation. |

The gap recurrence for the four- and five-batch arguments is implemented by identical copies of `machine.py`. The main script checks that they agree. Each directory can therefore use ordinary local imports. The SHA-256 manifest covers the papers and data inputs. Search heuristics and recorded logs are unnecessary to check the unrestricted bounds.

## C implementation and case study

The default verification runs [systems/check.sh](../systems/check.sh). It regenerates the C tables from the checked C++ masks and layouts, tests all local transitions through volume 11, checks the pool and two first-fit implementations, replays archived SQLite requests and runs a caller-serialized thread test. A fresh SQLite run and the optional sanitizers are documented [separately](../systems/README.md). Timings are observations. Section 5 of the [companion](../papers/supporting_results.pdf) derives the capacity and byte comparisons summarized in Section 8.3 of the main paper.

## Regional optimality

[The search driver](../research/five_batches/regional.py) first enumerates binary layouts up to width 23. It leaves 608 candidate profiles, 413 after dominance and 201 after padding. In the [case index](../research/five_batches/case_index.tsv) each candidate is matched to a tested profile at the same width with equal or weaker obligations. There are 194 distinct checks. If a weaker profile cannot be served, the stronger profile cannot be served either.

The default run regenerates that list and checks the coverage. To reestablish the exclusions, run one of the two commands in the [five-batch instructions](../research/five_batches/README.md). The consolidated replay solves each of the 201 profiles directly. The staged replay reproduces the 194 recorded exclusions with their original variants.

## Rebuild the manuscript

Follow the [build instructions](../manuscript/README.md) to regenerate [three_sizes.pdf](../papers/three_sizes.pdf), [supporting_results.pdf](../papers/supporting_results.pdf) and [by_hand.pdf](../papers/by_hand.pdf). The default verification compares the TeX sources for the printed survivor and pair tables to the checked Python inputs, recomputes the patch maxima, checks the 31 fixed-list rows, weight witnesses and layouts in Appendix B, and compares the timing tables to the archived raw measurements. These checks do not require a TeX installation.

## Rebuild the three supplemental notes

The original PDF sources use ReportLab and the Lato and DejaVu fonts. See the font paths at the start of each script. Regeneration replaces the PDFs under `papers/`. Rendering may differ across versions. Review the changed pages before updating the manifest.

```sh
for part in hand_proof four_batches five_batches
do
  (cd "research/$part" && python3 report.py)
done
```

## Interpreting the result

The weakest requirement for an upper bound is one valid online policy. An impossibility proof must include every policy, including one that remembers the history. For the regional exhaustion, the set of boards reachable under any successful policy remains in the decreasing languages. If a word is reachable after two different histories, either history witnesses an allowed response to each legal request. This justifies searching board sets even for history-dependent policies.

The width-23 exclusion applies only when the global guarantee follows by summing local thresholds. A wider region or a different global method may do better. The [all-width argument](optimality.md) explains the precise logical connection to the unrestricted constant.
