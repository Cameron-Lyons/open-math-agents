# Five quartic frontiers for adaptive search

[Eight-page proof](Proof.pdf) · [Verifier](verify.py) · [Expected output](verification.txt) · [Width calculator](frontier.py)

One hidden item lies in each of two disjoint sets. A test chooses any subset of the union and returns the number of hidden items it contains. Each choice may depend on earlier replies. Let $n(k,h)$ denote the largest number of columns searchable in $k$ tests when there are $h$ possible rows.

**With 21 rows and 126 tests the maximum is exactly $2^{126}-30{,}399{,}905$ columns.** Every optimal first test divides the rows into groups of 17 and four. One such test selects 17 rows and $2^{125}-9{,}445{,}059$ columns.

## The formulas

For each row below and every integer $k$ at least the indicated starting value,

$$
n(k,h)=2^k-\sum_{i=0}^4 c_i\binom{k}{i}.
$$

| Rows | Start | Forced first row split | $c_0$ | $c_1$ | $c_2$ | $c_3$ | $c_4$ |
| ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: |
| 17 | 241 | 1 + 16 | 313 | −111 | 33 | −7 | 1 |
| 18 | 155 | 2 + 16 | 5926 | −1183 | 194 | −24 | 2 |
| 19 | 195 | 2 + 17 | 10942 | −2170 | 348 | −41 | 3 |
| 20 | 150 | 3 + 17 | 16718 | −3258 | 510 | −58 | 4 |
| 21 | 126 | 4 + 17 | 22502 | −4347 | 672 | −75 | 5 |

Each interval has one attaining tree of row choices ending in disjoint unions of stars. The individual tests select column counts that depend on $k$. The upper bounds on width hold already for $k\ge33$. The starting values for equality are sufficient. The earliest possible starts remain unproved here.

These results address [Fedor Karpelevitch’s fixed-shore questions in §5.2](https://arxiv.org/pdf/2611.09076v2#page=8). The common derivation gives explicit thresholds and a proof for the 21-row case beyond the earlier families with one to four rows above a power of two.

## Moving one item

For all $k\ge100$ and $2\le m\le21$, the verifier also proves

$$
n(k,m-1)\ge n(k,m)+1.
$$

Thus a searchable rectangle of size $n\times m$ with $n\ge m$ stays searchable after changing the sizes to $n+1$ and $m-1$. This establishes a range of [Conjecture 5.1](https://arxiv.org/pdf/2609.38489#page=9). The general conjecture remains open.

## Reproduce the proof

Use Python 3.9 or newer in this directory. All three scripts use only the standard library.

```sh
python3 -B verify.py
python3 -B frontier.py 21 126
python3 -B frontier.py --self-test
```

* [induction.py](induction.py) builds the lower bounds on deficits from zero tests. It enumerates 3,506 row profiles and checks 722,274 distinct triples of children. A simultaneous induction verifies the polynomials. The opening argument inspects 38 second cuts for the exceptional 3 + 18 split.
* [verify.py](verify.py) checks all 24 [strategy files](strategies) with integer coefficients in the binomial basis. The only external sufficiency input is [Karpelevitch’s Theorem 1.3 for star forests](https://arxiv.org/pdf/2609.38284v2#page=2). The largest terminal here has 21 stars.
* [frontier.py](frontier.py) computes an exact width and an optimal opening within the proved intervals. The self-test follows each tree at eight individual budgets, working directly with column sizes. The proof for all budgets is in the first command.

The strategies were found with numerical optimization. The verifier requires no optimizer. The [typesetting source](typeset/Proof.typ), [style](typeset/style.typ), [self-test output](examples.txt) and [file hashes](SHA256SUMS) are included.

