# Moving one item between two sets

[Read the 15-page proof](Proof.pdf) · [Check the certificates](verify.py) · [Look up a first query](move.py) · [Read the verification output](verification.txt)

Two disjoint sets each contain one hidden item. An adaptive test selects a subset of their union and returns how many hidden items it contains. The aim is to identify both.

**Theorem.** Suppose $2 \le m \le 17$, $n \ge m$ and $k \ge 0$. If $n$ columns and $m$ rows can be searched in $k$ tests, so can $n+1$ columns and $m-1$ rows. This establishes [Karpelevitch's Conjecture 5.1](https://arxiv.org/pdf/2609.38489#page=9) in this range. The unrestricted conjecture remains open in this work.

The new cases at unrestricted budgets are 16 and 17 rows. This directory includes the earlier checks through 15 rows. Here are examples of the new comparisons. Every entry in the third column is an upper bound on the original width. Each entry in the fourth comes with a strategy.

| Tests | Original rows | Upper bound | Width reached after moving one row | Guaranteed gain |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 17 | 777 | 778 | 1 |
| 11 | 17 | 1,699 | 1,700 | 1 |
| 12 | 17 | 3,615 | 3,617 | 2 |
| 48 | 16 | $2^{48}-78{,}340$ | $2^{48}-77{,}165$ | 1,175 |
| 48 | 17 | $2^{48}-105{,}717$ | $2^{48}-96{,}163$ | 9,554 |

## Try an example

Run from this directory with Python 3.9 or later.

```sh
python3 -B move.py 17 11
```

The first query of the strategy on 16 rows selects six rows and 820 of the 1,700 columns. The other columns number 880. For any requested smaller width, delete the surplus columns and simulate the same tree on the remaining items.

## Verification

For the shortest run, compile the optional C++17 implementation of the weighted bounds. Its only numerical inputs from Python are deficits of single rectangles from the cited base results.

```sh
c++ -std=c++17 -O3 weights.cpp -o weights
python3 -B verify.py --engine ./weights
```

The Python-only verifier uses the standard library. Its weighted table is much slower. Both commands below recompute that table from scratch. The second compares every entry against the independently implemented C++ recurrence.

```sh
python3 -B verify.py
python3 -B verify.py --engine ./weights --compare
```

The last line of a successful run is `All checks passed.` The file [SHA256SUMS](SHA256SUMS) covers the proof, sources, inputs and transcript. The verification arithmetic uses integers throughout. The finite search for certificate data is unnecessary for replay.

## What to inspect

- [transfer.py](transfer.py) compares all budgets. It checks every finite pair through nine tests, compares 38 budgets directly at each height from 2 to 17, and handles all larger budgets by polynomial inequalities.
- [positive.py](positive.py) follows all three replies of each test. [curve.py](curve.py) checks polynomial constructions in the binomial basis and proves the necessary bounds by simultaneous induction over 1,212 profiles and 143,710 transitions.
- [upper.py](upper.py) and [weights.cpp](weights.cpp) compute 48 values on each of 25,815 weighted profiles. [resource7.py](resource7.py) reconstructs an additional constraint at seven tests from 16 nonnegative price lists. The exclusion checker combines inequalities using nonnegative integer coefficients.
- The largest short proof, for 17 rows and 11 tests, is in [17-11.json.gz](proofs/17-11.json.gz). It checks 28,616 combinations. Its matching strategy is in [bridge-16.json](plans/bridge-16.json). The [sixteen-row polynomial strategy](formulas/sixteen.json) takes over at 48 tests.
- The earlier [ten-row paper](https://github.com/Cameron-Lyons/open-math-agents/tree/cc591533bf9dc610b965eb6c21cf14eec9768c39/certificates/TenRows) explains the additional ten-row values and opening checks. A [different argument](https://github.com/Cameron-Lyons/open-math-agents/tree/f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers) covers heights through 21 for budgets from 100 onward.

## Mathematical inputs

The finite tables in [bounds.txt](bounds.txt) use [Karpelevitch, Appendix C.1](https://arxiv.org/pdf/2609.38489) through eight tests and the [complete nine-test frontier](https://github.com/Cameron-Lyons/open-math-agents/tree/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier) at nine. For the exact continuations through eight rows see [Supplement S1](https://arxiv.org/pdf/2611.09076v2#page=10). The converse for at most sixteen disjoint stars is [Appendix A.2](https://arxiv.org/pdf/2609.38284v2#page=22). The argument here is a computer-assisted mathematical proof, with the integer certificate checks supplied in source form.

