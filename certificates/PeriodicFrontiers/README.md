# Exact search with 24 and 25 rows

[12-page proof](Proof.pdf) · [Proof checker](verify.py) · [Run a search](search.py) · [Verification output](verification.txt) · [Simulation results](simulations.txt)

One hidden item belongs to each of two disjoint sets of sizes $H$ and $n$. A test selects a subset of the union and counts the selected hidden items. Write $n(k,H)$ for the greatest searchable width with $k$ adaptive tests. Let $C_i=\binom{k}{i}$ and write $[P]\in\{0,1\}$ for the indicator of $P$.

## Results

The table gives the **exact deficit** $2^k-n(k,H)$, its proved range and the row split of every optimal first test.

| Rows | Deficit | Tests | Required row split |
| --- | --- | --- | --- |
| 24 | $8 C_4 - 126 C_3 + 1167 C_2 - 7659 k + 39821 - \lfloor k/2 \rfloor$ | $k \ge 97$ | 17 and 7 |
| 25 | $9 C_4 - 143 C_3 + 1330 C_2 - 8724 k + 45295 - \lfloor k/6 \rfloor - [k \equiv 4 \pmod 6]$ | $k \ge 97$ | 17 and 8 |

These resolve the 24- and 25-row cases of [Karpelevitch's fixed-shore questions in §5.2](https://arxiv.org/pdf/2611.09076v2#page=8), where periodic lower-order terms enter the exact frontier. The deficit lower bounds hold already from $k \ge 50$ for 24 rows and $k \ge 83$ for 25 rows. Eight [exact strategies](trees) (two mod-2 trees for 24 rows and six mod-6 trees for 25 rows) attain the bounds throughout $k \ge 97$, sharing a single tree of row choices at each height while varying the column counts by residue class. The starting threshold $k \ge 97$ is sufficient and may admit further reduction.

For $H \in \{24, 25, 26\}$ and $k \ge 97$ we also prove

$$
n(k, H-1) \ge n(k, H) + 1,
$$

extending [Conjecture 5.1 on antidiagonal transfer](https://arxiv.org/pdf/2609.38489#page=9) through 26 rows in this budget range. In particular, the 26-row transfer follows directly from the unique $17+8$ forced opening at 25 rows: no first test on 26 rows can leave $8$ or $17$ selected rows after every single-row deletion. Both general questions remain open for unrestricted parameters.

## Verify

Use Python 3.9 or later with the standard library. Run from this directory.

```sh
python3 -B verify.py
python3 -B simulate.py
```

* [weights.py](weights.py) proves seven auxiliary quadratic bounds from $t \ge 24$ across 434 weighted profiles with weights in $\{1,2\}$. [corner.py](corner.py) carries simultaneous weighted upper bounds down the mixed reply tree to prove the parity-corrected bound $4\binom{t}{2} - 12t + 41 - \lfloor (t+1)/2 \rfloor$ for profile $(7,1)$ at $t \ge 32$.
* [lower.py](lower.py) combines these bounds with [Karpelevitch's eight-row theorem](https://arxiv.org/pdf/2611.09076v2#page=2) in a period-6 recurrence over 9,296 row profiles and 8,320,382 symmetry-reduced row choices, using full unit-weight allocations on $(9,1,1)$, $(9,1,1,1)$ and $(18,5,2)$. It certifies the infinite tails by simultaneous induction from base 198 and proves strict penalties at every non-optimal opening. [common.py](common.py) supplies forward-difference arithmetic and target formulas.
* [verify.py](verify.py) runs the auxiliary and global lower-bound checks, traverses all ten strategy files in [trees](trees) (eight exact trees and two 23-row transfer trees), checks every star-forest leaf against [Karpelevitch's Theorem 1.3](https://arxiv.org/pdf/2609.38284v2#page=2) (maximum support 25 stars, within the 29-star limit), and verifies transfer for $H=24,25$.
* [simulate.py](simulate.py) exercises the flow-based star continuation at all 32,604 leaves of the eight exact trees and runs 1,776 end-to-end searches against an oracle.

## Reconstruct a search

```sh
python3 -B search.py 24 97 23 -1
python3 -B search.py 25 400 12 314159 --trace
```

The arguments give row count ($24$ or $25$), test budget ($k \ge 97$), hidden row and hidden column (zero-based; negative columns count from the right). With `--trace` each step prints the selected row and column half-open intervals.

At 400 tests, the maximum searchable width is $2^{400}-7{,}162{,}085{,}021$ for 24 rows and $2^{400}-8{,}045{,}436{,}328$ for 25 rows.

[Typst source](typeset/Proof.typ) · [Checksums](SHA256SUMS)
