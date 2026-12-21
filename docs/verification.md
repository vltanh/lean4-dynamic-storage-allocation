# Verification guide

## Lean and Comparator

Use [Elan](https://github.com/leanprover/elan), Python 3.10 or newer, Bash and GNU coreutils from the repository root. [Lean](../lean-toolchain) and [Mathlib](../lakefile.toml) use `v4.37.1`. [Lake's manifest](../lake-manifest.json) pins the package revisions.

```sh
lake exe cache get
lake build
bash scripts/check.sh
lake env lean scripts/Audit.lean
lake env lake comparator --config=Palomar/comparator.json
```

The [Challenge](../Palomar/Challenge.lean) contains intentional `sorry` proofs for the comparison. The [Solution](../Palomar/Solution.lean) imports the library independently. On Linux the Comparator command uses bubblewrap and the toolchain's NanoDa and Lean kernels. [Audit.lean](../scripts/Audit.lean) loads the proof bodies and checks every declaration in the library and Solution, including private helpers. Its allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

[check.sh](../scripts/check.sh) checks the SHA-256 manifest, reconstructs the cell languages, compares the generated [regional plans](../scripts/plans.py) and [rounding witnesses](../scripts/rounding.py) with the Lean data, and exercises the [Python allocator](allocator.md). The Lean proofs check the data by kernel reduction. [check_sync.py](../scripts/check_sync.py) compares the shared definitions and theorem signatures with the Challenge, verifies the [Comparator list](../Palomar/comparator.json) and checks the audit imports. Use `python3 scripts/check_sync.py --write` to regenerate these from the library and Solution.

The [metadata](../Palomar/formalization.yaml) describes the precise scope of the statements. The manual [preflight workflow](../.github/workflows/palomar_preflight.yml) takes its source from the selected GitHub commit. Local checks do not establish a hosted preflight result.

## Paper and implementation checks

Use Linux, NumPy, a C11 compiler with POSIX threads, g++ with C++17 support and gzip in addition to the tools above. Keep Python and C++ assertions enabled. These commands do not invoke Lean.

```sh
bash scripts/verify.sh
JOBS=3 bash scripts/verify.sh --regional
```

The default run checks the unrestricted estimates and the regional case index. The regional option includes the full safety games. Omitting `JOBS` uses a single worker. Memory use grows with parallelism.

## Checking the compact policy by hand

Section 5 of the [main paper](paper/main.pdf) proves the compact policy. The [shorter hand proof](paper/by_hand.pdf) lists the ten unit marks, pair and triple starts and every forbidden combination on page 2. For units the seven other positions pay for marks excluded by the rules. For pairs the proof forces occupancy in two end intervals and the central six positions. For triples it derives the cheapest ways to hit successive intervals and rules out each affordable completion. This replaces exhaustive state checking for the mathematical guarantee of the width-17 cell. Section 6 of the main paper and Section 3 of the short proof share the finite remainder layouts. The implementation checks below cover the specific C layouts, bit encodings, API and replay behavior.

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

The [verification script](../scripts/verify.sh) compares the four-batch and five-batch copies of `machine.py` byte for byte. Each directory uses its local copy to compute the gap recurrence. The [SHA-256 manifest](../scripts/SHA256SUMS) covers the papers and data inputs. Search heuristics and recorded logs are unnecessary to check the unrestricted bounds.

## C implementation and case study

The default verification runs [systems/check.sh](../systems/check.sh). It regenerates the C tables from the checked C++ masks and layouts, tests all local transitions through volume 11, checks the pool and two first-fit implementations, replays archived SQLite requests and runs a caller-serialized thread test. A fresh SQLite run and the optional sanitizers are documented [separately](../systems/README.md). Timings are observations. Section 5 of the [companion](paper/supporting_results.pdf) derives the capacity and byte comparisons summarized in Section 8.3 of the main paper.

## Regional optimality

The [search driver](../research/five_batches/regional.py) enumerates binary layouts through width 23 and filters the possible violations by dominance and padding. The [case index](../research/five_batches/case_index.tsv) matches a candidate to an equal or weaker profile at the same width. If the weaker profile cannot be served, neither can the stronger one.

The default run checks this coverage. The regional option recomputes the exclusions directly, then runs [exact.py](../research/five_batches/exact.py). That test excludes the missing positive slacks and rules out two complementary profiles serving $(19,18,17)$ in total width 32. These are the finite inputs to [`Allocation.regionalMinimum`](../Palomar/Solution.lean). The [alternative replay](../research/five_batches/README.md) of the case index covers only the nonnegative slack inequality. The unrestricted upper bound and the constructive half of the regional formula need none of these searches.

## Rebuild the manuscript

Follow the [build instructions](paper/README.md) to regenerate [main.pdf](paper/main.pdf), [supporting_results.pdf](paper/supporting_results.pdf) and [by_hand.pdf](paper/by_hand.pdf). The default verification compares the TeX sources for the printed survivor and pair tables to the checked Python inputs, recomputes the patch maxima, checks the fixed-list rows, weight witnesses and layouts in Appendix B, and compares the timing tables to the archived raw measurements. These checks do not require a TeX installation.

## Rebuild the supplemental notes

The original PDF sources use ReportLab and the Lato and DejaVu fonts. See the font paths at the start of each script. Regeneration replaces the PDFs under `docs/paper/`. Rendering may differ across versions. Review the changed pages before updating the manifest.

```sh
for part in hand_proof four_batches five_batches
do
  (cd "research/$part" && python3 report.py)
done
```

## Interpreting the result

The weakest requirement for an upper bound is one valid online policy. An impossibility proof must include every policy, including one that remembers the history. For the regional exhaustion, the set of boards reachable under any successful policy remains in the decreasing languages. If a word is reachable after two different histories, either history witnesses an allowed response to each legal request. This justifies searching board sets even for history-dependent policies.

The width-23 exclusion applies only when the global guarantee follows by summing local thresholds. A wider region or a different global method may do better. The [all-width argument](optimality.md) explains the precise logical connection to the unrestricted constant.
