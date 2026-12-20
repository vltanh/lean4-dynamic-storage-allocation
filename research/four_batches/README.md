# Two rounds of pairs in online storage allocation

Read [the four-batch paper](../../papers/allocation_four_batches.pdf) for the proof. For a line of H integer positions, peak live volume M, and immovable contiguous blocks of sizes 1, 2 and 3, the certificate gives

    275 H >= 482 M - 627.

The [five-batch paper](../../papers/allocation_five_batches.pdf) improves both unrestricted estimates. The new proof separates unrestricted allocation from the 7/4 staged game using a single additional release round between pair batches. The numerical condition on G alone has sharp leading constant 482/275. Other strategies may use information that this test discards.

This is a computer-assisted proof draft. The checker is separate from the search. The package contains no Lean formalization and has not undergone external review.

## Verify

Use Python 3.10 or newer with NumPy and assertions enabled. In this directory run

```sh
bash replay.sh
```

* **machine.py** builds the integer score machines from the gap recurrence. It does not read any generated tables.
* **verify.py** checks the inductive proof in **certificate.txt.gz**. Its rows are lower bounds. Every transition is checked against the mathematical recurrence, including the surcharge for each input bit. It uses 64-bit integers with explicit input bounds and no floating-point optimization.
* **periods.py** computes the full nondominated row sets for repeated words and checks recurrence by exact normalized equality. The output gives the word, width, unit count, first and second matching copy counts, gain, row count, score at the first occurrence and gain per copy. The first two lines prove the method limitation on page 5. The other lines give comparison periods.
* **test.py** checks the score machine and deletion choices directly on every legal board up to width nine. These checks are supplementary.
* **adversary.py** extracts the first survivors from the certificate by tracing the same choices for every possible incoming state. This yields a guaranteed lower bound and need not attain the exact maximum G. The later deletion sets are obtained by maximizing the inner scores by dynamic programming. Each pass takes linear time in the width after loading the fixed tables. Input boards use one symbol per hole or whole block. A pair is written once and spans two addresses.
* **demo.py** demonstrates the adversary at M = 929, using the staged layout and first pair plan, then leftmost placement. The example's loss at volume 839 depends on this policy. The theorem holds for every deterministic policy.
* The demonstration imports the [staged allocator](../hand_proof/staged.py). The adaptive 9/5 policy used for comparison appears on pages 19–22 of the [three-stage paper](../../papers/allocation_hand_proof.pdf).
* **replay.log** records a successful run. The search is optional.

## Certificate format

The first line contains the score multiplier, unit charge, width charge, zero auxiliary multiplier, number of families, number of stored vectors and dimension. The next lines give the stored vectors. Each family then occupies one line. The family begins with a reserved zero and the item count, followed by vector-index and shift pairs. For each bit u in order 0, 1 the line gives a target family index followed by one code per target item. Dividing a code by u+1 gives a source item index and a remainder of 0 for dropping or 1 for keeping. Indices start at zero. Family 0 is the empty suffix. Scalar entries such as 1000000 are literal finite integers in the checker.

## Optional reproduction of the search

Use GNU C++17 and Python 3. Run the following from this directory. The checker can verify any regenerated witness separately.

```sh
python3 machine.py > machine.dat
g++ -std=c++17 -O3 -march=native search.cpp -o search
./search 33 119 -11 0 regenerated.txt < machine.dat
python3 verify.py regenerated.txt
gzip -dc certificate.txt.gz | cmp - regenerated.txt
```

The supplied search regenerated the same decompressed certificate byte for byte in the preparation environment. Search heuristics and enumeration order are unnecessary for verification. Rendering the optional report script requires ReportLab and the font paths at its top. The script writes its PDF into the repository’s papers directory.
