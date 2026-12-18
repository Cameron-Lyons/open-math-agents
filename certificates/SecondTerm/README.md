# The second term in fixed-shore search

[16-page proof](Proof.pdf) · [Reconstruct strategies](frontier.py) · [Check the inequalities](audit.py) · [Verification output](verification.txt) · [Extended checks through 25 rows](extended.txt)

One item is hidden in each of two sets of sizes $H$ and $n$. Each test selects a subset of their union and reports the number of hidden items selected. Let $n(k,H)$ denote the maximum searchable width with $H$ rows and $k$ adaptive tests.

## Result

[Karpelevitch's Theorem 2 and §5.2](https://arxiv.org/pdf/2611.09076v2#page=8) give the leading term of the deficit and ask about its lower terms. Fix $d\ge2$, $P=2^d$, $q=P/2$ and $H=P+z$. **For every integer $1\le z\le q+1$ we obtain the second term** as $k$ tends to infinity.

$$
2^k-n(k,H) = z\binom{k}{d} + \big(q+2-z(P+1)\big)\binom{k}{d-1} + O_H(k^{d-2}).
$$

The proof allows every adaptive strategy. It also determines exactly which opening row counts attain these two terms. Write $j$ for the smaller of the two row parts.

| Rows above $P$ | All matching $j$ |
| --- | --- |
| $z=1$ | $1$ through $q$ |
| $z=2$ | $2$ through $q$ |
| $3\le z\le q$ | $z-1$ through $q$ |
| $z=q+1$ | $q$, and also $q-1$ when $q\ge4$ |

Each construction uses a fixed finite tree of row choices ending in star forests. For example, with 22 rows the two terms are $6\binom{k}{4}-92\binom{k}{3}$. The openings 5 + 17, 6 + 16, 7 + 15 and 8 + 14 all attain them. The smaller terms may distinguish those openings. For $q+1<z\le P$, page 2 gives two bounds and leaves the exact second term open.

## Reproduce the examples

Use Python 3.9 or later in this directory. Only the standard library is needed.

```sh
python3 -B frontier.py 22 400
python3 -B frontier.py 25 20000 --opening 7 --path
python3 -B audit.py
python3 -B audit.py --profiles 25
```

The first command reconstructs a strategy for $2^{400}-5{,}627{,}132{,}757$ columns. Its first query selects five rows and $2^{399}-3{,}869{,}909{,}891$ columns. This is an attainable width at 400 tests. The asymptotic result leaves the exact maximum at that budget open.

The second command uses the additional opening in the last line of the table. The path lists the row intervals and both column deficits at each step on the history of replies of one. Each pure reply has the explicit completion in §§9–14. At small budgets the program may reject an example when the construction lacks capacity or the prescribed reserves. That outcome cannot rule out other strategies.

The mathematical proof is self-contained. The optional checks enumerate profile inequalities, compare first and second cuts, and compute finite differences of the actual construction costs. The extended run checks 9,284 profiles and 16,634,622 row cuts. The two output files above record the expected results. The source of the typeset paper is in [typeset](typeset/Proof.typ).

