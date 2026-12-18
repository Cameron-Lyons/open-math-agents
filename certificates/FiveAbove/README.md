# Five rows above a power of two

[Read the 23-page proof](Proof.pdf) · [Check the proof](verify.py) · [Reconstruct an opening](opening.py) · [See the output](verification.txt)

**With 37 rows and 600 tests the largest searchable width is exactly $2^{600}-2{,}482{,}330{,}084{,}280$.** Select four rows and $2^{599}-1{,}710{,}963{,}762{,}104$ columns in the first test. Every optimal opening has the same row counts up to complement.

One hidden item lies in each of two disjoint sets. A test selects a subset of their union and reports how many hidden items it contains. Subsequent tests can depend on all earlier replies. Write $n(k,H)$ for the maximum width with $H$ rows and $k$ tests.

## What is proved

For $d\ge4$, $H=2^d+5$, and every integer $k\ge5H^7$, the deficit $2^k-n(k,H)$ is the degree-$d$ polynomial on page 1. The optimal first cut must split the rows into four and $2^d+1$. One finite tree of row cuts attains the optimum over the entire interval. This answers the lower-term and fixed-pattern questions in [Karpelevitch, §5.2](https://arxiv.org/pdf/2611.09076v2#page=8) for this family.

Sections 19–21 give smaller sufficient thresholds. The first column of budgets is where the proof rules out every larger width. The second is where the construction attains the bound.

| Rows | Exclusion from | Equality from | Required row split |
| ---: | ---: | ---: | ---: |
| 37 | 490 | 600 | 4 + 33 |
| 69 | 2,632 | 2,700 | 4 + 65 |
| 133 | 14,358 | 15,000 | 4 + 129 |
| 261 | 74,786 | 75,000 | 4 + 257 |

At 37 rows the coefficients in the basis $\binom{k}{i}$, starting with $i=0$, are $(-1939570,257538,-28262,2424,-147,5)$. The earlier [21-row case](https://github.com/Cameron-Lyons/open-math-agents/tree/f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers) gives the same polynomial at $d=4$ as the formula here and already establishes equality from 126 tests.

In each proved equality interval, deleting one row frees enough capacity for at least one more column. This proves a range of [Conjecture 5.1](https://arxiv.org/pdf/2609.38489#page=9). At 37 rows and 600 tests the construction gains at least 1,507,207,331 columns on moving to 36 rows. The general conjecture and the least possible starting budgets remain open in this work.

## How to check it

Use Python 3.9 or newer. There are no dependencies outside the standard library.

```sh
python3 -B verify.py
python3 -B formula.py --degree 5 --tests 600
python3 -B opening.py --degree 5 --tests 600
```

* [gains.py](gains.py) checks the linear base and the finite coefficient comparisons in the uniform induction, including the extension to unbounded excess. Sections 4–7 give the proof of that reduction.
* [formula.py](formula.py) evaluates the closed form and computes its coefficients exactly. Below the proved threshold it labels a polynomial evaluation separately.
* [checks.py](checks.py) checks the earlier budgets by forward differences and constructs a single schedule for each size. Run `python3 -B checks.py 5` to check the specialization to 37 rows only.
* [opening.py](opening.py) replays a specified budget using integer charges for the actual column pieces. It assigns all ranks, reconstructs local cuts, and enumerates row and column labels. At the first 37-row budget it checks 16,512 such pairs.
* [verify.py](verify.py) runs the induction checks and all four numerical replays. The analytic parts of the proof are in the [paper](Proof.pdf). This is a mathematical proof with finite certificates, without a claim of Lean formalization.

The [typesetting source](typeset/Proof.typ), [style file](typeset/style.typ), and [hashes](SHA256SUMS) are included.

