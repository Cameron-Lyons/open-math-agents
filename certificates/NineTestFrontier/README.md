# The complete nine-test boundary for two populations

[Manuscript, 21 pages](Limits.pdf) · [All 94 boundary rows](frontier/boundary.csv) · [Verification guide](frontier/README.md) · [Verification log](verification.txt)

One defective item is hidden in each of two disjoint sets. Each adaptive test reports how many of the two items belong to the chosen subset. This package gives a computer-assisted solution of the bipartite problem left incomplete in [Fedor Karpelevitch’s §3.3](https://arxiv.org/pdf/2609.38489#page=5).

For sizes $a\ge b\ge1$, nine tests suffice exactly when $b\le94$ and $a\le w_b$, where $w_b$ is the second column in [boundary.csv](frontier/boundary.csv). In particular,

- The largest rectangle is **98 by 92**, with **9,016** candidate pairs. It is unique up to exchange.
- The values at 18 and 19 are **332** and **325**, respectively.
- There are **32,500** feasible ordered pairs of positive population sizes.

The 95 nine-test strategies identify all 709,992 labeled pairs across the examples. The upper proof derives the smaller rectangle bounds, validates the price inequalities with integers and generates all excluded cases. The checks run offline and require no precomputed groups or third-party solver.

## One population

With exactly two defectives in a single population, 192 items are searchable in ten tests. The only first divisions attaining this maximum are **112 plus 80** and **111 plus 81**, up to complementation. Both strategies are included. [openings.csv](frontier/openings.csv) lists every optimal first division for sizes 3 through 192. The exhaustive replay covers 4,416 strategies and 34,794,331 hidden pairs.

## Run locally

Use Python 3.9 or newer and a C++17 compiler. Start in this directory.

```sh
cd frontier
python3 -B solve.py 18
python3 -B solve.py 19 325 --hidden 10 25
python3 -B confirm.py --quick
python3 -B confirm.py --jobs 4
python3 -B openings.py --all
```

Only the full `confirm.py` run needs C++. It is the computational step establishing the exclusions. The last command independently exercises the first-division table. See [the guide](frontier/README.md) for individual cases and the original list counts.

## Sources and scope

Karpelevitch established the earlier rectangle table and the single-population thresholds through ten tests and reported part of the nine-test boundary. His [fixed-shore paper](https://arxiv.org/pdf/2611.09076v2) gives the first eight nine-test entries. The manuscript credits earlier constructions and the weighted-history method. This work concerns the bipartite table, with a corollary for optimal openings. The maximum at eleven tests for a single population is separate.

The public research notes are archived in [notes.json](frontier/notes.json). The paper is submitted for review. The [Typst sources](typeset/limits.typ) and [SHA-256 checksums](SHA256SUMS) accompany the calculation.


## Equal populations with ten tests

[Proof, 13 pages](ten/Square.pdf) · [Verification guide](ten/README.md) · [Strategy](ten/square162.txt) · [Full log](ten/verification.txt)

With one defective in each of two groups of the same size, **162 is the largest common size searchable in ten tests**. The construction identifies all 26,244 pairs. The upper proof for 163 needs just eleven of the nine-test exclusions. This calculation can run independently of the full table.

From this directory, run

```sh
python3 -B ten/labels.py --hidden 10 25
python3 -B ten/check.py --full --jobs 3
```
