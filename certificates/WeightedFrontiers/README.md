# Exact search with 22 and 23 rows

[12-page proof](Proof.pdf) · [Proof checker](verify.py) · [Run a search](search.py) · [Verification output](verification.txt) · [Simulation results](simulations.txt)

One hidden item belongs to each of two disjoint sets of sizes $H$ and $n$. A test selects a subset of the union and counts the selected hidden items. Write $n(k,H)$ for the greatest searchable width with $k$ adaptive tests. Let $C_i=\binom{k}{i}$.

## Results

The table gives the **exact deficit** $2^k-n(k,H)$, its proved range and the row split of every optimal first test.

| Rows | Deficit | Tests | Required row split |
| --- | --- | --- | --- |
| 22 | $6 C_4 - 92 C_3 + 838 C_2 - 5461 k + 28332$ | $k \ge 112$ | 17 and 5 |
| 23 | $7 C_4 - 109 C_3 + 1003 C_2 - 6569 k + 34144$ | $k \ge 106$ | 17 and 6 |

These are cases of [Karpelevitch's question on lower terms and finite families of initial row choices](https://arxiv.org/pdf/2611.09076v2#page=8). We prove the lower bounds on the deficit from 37 and 58 tests, respectively. The three [exact strategies](trees) attain them in the ranges in the table. The budget thresholds are sufficient and may admit improvements.

For $H=22,23$ and $k \ge 100$ we also prove $n(k,H-1)\ge n(k,H)+1$, giving two cases of [Conjecture 5.1 on antidiagonal transfer](https://arxiv.org/pdf/2609.38489#page=9). Both general questions remain open here.

## Verify

Use Python 3.9 or later with the standard library. Run from this directory.

```sh
python3 -B verify.py
python3 -B simulate.py
```

* [weights.py](weights.py) proves seven auxiliary inequalities by assigning weights one and two to individual deficits. It checks 434 weighted profiles. The unit price for five rows and three stars has a parity term.
* [lower.py](lower.py) enumerates 5,763 profiles and 3,134,656 row cuts after symmetry reduction. It checks the induction inequalities separately in each parity and proves strict penalties at every competing opening. [common.py](common.py) supplies polynomial operations and the target values.
* [verify.py](verify.py) traverses all five strategy files and checks capacities, the reuse of column pieces across replies, and every necessary star subset inequality by sorted prefixes. The proof uses [Karpelevitch's Theorem 1.3](https://arxiv.org/pdf/2609.38284v2#page=2) only within its support limit. The checker does not call an optimization solver.
* [simulate.py](simulate.py) tests the first star continuation at all 7,827 leaves of the three exact strategies and runs 536 full searches. This exercises the implementation. The universal conclusions follow from the proof and the integer checker.

## Reconstruct a search

```sh
python3 -B search.py 22 112 21 -1
python3 -B search.py 23 400 12 314159 --trace
```

The arguments give row count, test budget, hidden row and hidden column. Indices start at zero. Use a negative column to count from the right. The search receives only the oracle's replies. With `--trace` each test prints the selected row and column intervals, including the left endpoint and excluding the right. A flow calculation supplies actual tests at star forests.

At 400 tests the maximum for 22 rows is $2^{400}-5{,}395{,}170{,}132$. This gains 231,962,625 columns over the construction in [The second term in fixed-shore search](https://github.com/Cameron-Lyons/open-math-agents/blob/20f9dd12bf5af44566cfbc7cf039d5706f0c8f68/certificates/SecondTerm/Proof.pdf).

[Typst source](typeset/Proof.typ) · [Checksums](SHA256SUMS)

