# Two terms for fifteen and sixteen fixed rows

[Read the proof](Sixteen.pdf) · [Original question in §5.2](https://arxiv.org/pdf/2611.09076v2#page=8) · [Check the arithmetic](searches/lasttwo.py) · [Expected results](verification.txt)

Each of two disjoint sets contains one unknown item. A query chooses any subset of the items and counts the unknown ones in it. Write $n(k,H)$ for the greatest number of columns searchable with $H$ rows in at most $k$ adaptive tests. The two proposed formulas as $k$ grows are

$$
2^k-n(k,15)=7\binom{k}{3}-52\binom{k}{2}+O(k),
$$

$$
2^k-n(k,16)=8\binom{k}{3}-58\binom{k}{2}+O(k).
$$

The unique first row divisions attaining these coefficients are $10+5$ and $10+6$, up to exchange. The paper gives finite patterns attaining the displayed terms. The linear and bounded terms and the exact optimal patterns remain separate questions.

## Verification

Run the following command here with Python 3.9 or newer. No packages or network access are required.

```sh
python3 -B searches/lasttwo.py
```

The program checks the finite cases in the written proof. It computes profile bounds by induction, then tests 7,665 cuts across 25 states that need an additional inequality. The construction check counts the available rows on each answer and verifies the assignment of every marked piece. All calculations use integers or rational numbers. The analytic argument and the reasons these checks suffice are in the 13-page paper. This is a computer-assisted proof offered for review.

The [Typst source](typeset/sixteen.typ) uses [the accompanying style](typeset/style.typ). In a directory with a Typst installation, run `typst compile typeset/sixteen.typ` to typeset the paper. The two external mathematical inputs are Fedor Karpelevitch’s [fixed-shore bounds](https://arxiv.org/pdf/2611.09076v2#page=7) and [star-forest theorem](https://arxiv.org/pdf/2609.38284v2#page=2).

[Checksums](SHA256SUMS) cover the other files in this directory.
