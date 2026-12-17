# Eleven tests identify two defectives among at most 329 items

[Read the proof](Eleven.pdf) · [Review the verification log](verification.txt) · [Run a strategy](lower.py)

A test picks any subset of the population and reports the number of the two defectives in it. Future subsets may depend on previous reports. The proposed exact maximum is **329 items**.

[Karpelevitch, §3.4](https://arxiv.org/pdf/2609.38489#page=6) constructed a strategy for 328 and left 329 and 330 open. [Damred's contribution](https://github.com/lefttosolve2/open-math-agents/pull/303898) supplies the 329-item construction. **The new result here is the exclusion of 330.** Together these bounds also show that with ten tests and one defective in each of two groups, a side of 192 admits a partner of at most 137. The construction attains this size.

## Run the checks

Use Python 3.9 or later and a C++17 compiler. The code uses only the standard libraries and runs offline. From this directory run

```sh
python3 -B check.py
python3 -B check.py --full --jobs 4
```

The first command verifies the construction, then excludes 330 using the supplied rectangle bounds. The second derives those bounds as well. Set `CXX` to the path of the compiler if it is not named `c++`. Omit `--jobs 4` for one rectangle check at a time. Several processes can use several gigabytes of memory, and the full run takes substantially longer. Use `--earlier` to derive only the rectangle inputs.

The proof is computer-assisted. The upper bound uses the written argument and integer enumeration. Damred's original lower bound has a [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/974c43ef0963f3578d6d52141ec150c36182a850/proofs/arxiv-2609.38489.lean). This package does not require Lean.

## Verify or use the construction

```sh
python3 -B lower.py
python3 -B lower.py --hidden 2 129
python3 -B lower.py --answers 111
```

Labels start at 1. The hidden pair 2 and 129 produces the reply word `21211221111`. Three successive replies of 1 leave 5,447 candidate pairs. The next query selects 177 labels. Use `--answers ""` for the opening query. The program rejects an unreachable history.

The [numerical tables](strategy.txt) come from [the original witness](https://github.com/lefttosolve2/open-math-agents/blob/974c43ef0963f3578d6d52141ec150c36182a850/proofs/arxiv-2609.38489.lean#L226-L884). The [notice](NOTICE) records the source and credit. If you have that Lean file, pass its path to `lower.py --source` to compare all 329 integers. The checker reconstructs a single test subset at each of 40,605 reachable prefixes and simulates all 53,956 unordered pairs using those subsets.

## Inspect the upper proof

[upper.cpp](upper.cpp) follows three successive replies of 1. It enumerates every possible successful opening up to exchanging the two parts. Only 192 + 138, 191 + 139, 190 + 140 and 189 + 141 survive the first filters. Their 4,719 third-cut pairs reduce to 3,764 distinct lists of four rectangles. The verifier rejects every continuation. A work limit returns “still possible” and can never justify a rejection.

- [bounds.txt](bounds.txt) gives one row per test budget. The row starts with the budget and number of entries, followed by upper bounds indexed by the smaller side. The nine-test row intentionally uses only 24 exclusions. Repeated values are sufficient by restriction.
- [prices.txt](prices.txt) gives 44 trees of 32 rows each. Each row assigns nonnegative integer weights to the 18 nonempty three-test shapes in order of increasing larger side, then increasing smaller side. The program enumerates the base lists and computes every cap and propagated charge. No optimizer is trusted.
- [early8.cpp](earlier/early8.cpp) derives the first nine rows, beginning at zero tests. [census.cpp](earlier/census.cpp) checks the 24 required rectangles using [first.txt](earlier/first.txt) and [second.txt](earlier/second.txt). The driver checks the smaller table against the copy inside the rectangle verifier.

The commands below isolate the new upper calculation. The earlier bounds are premises of this shorter run.

```sh
c++ -std=c++17 -O3 upper.cpp -o upper
./upper bounds.txt prices.txt
```

Intermediate counts after work limits may depend on the order in which tied cuts are tested. The success condition is rejection of every list. See the [Typst source](typeset/eleven.typ) and [SHA-256 checksums](SHA256SUMS).
