# Ten rows at every budget

[Read the proof](Proof.pdf) · [Evaluate a test budget](ten.py) · [Replay the certificates](verify.py) · [Expected output](verification.txt)

One hidden item lies in each of two disjoint sets. A test selects any subset of their union and returns the number of hidden items in it. Tests can depend on earlier replies. With ten items on the first side, how large can the second side be?

**At ten tests the answer is 898.** Select three rows and 442 columns in the first test. For 899 columns the proof rules out all possible first tests and continuations. The paper gives the exact answer at every budget and proves a change in the first test. Up to complement, every strategy at maximum width selects three rows for 10 through 27 tests and two rows for 28 or more.

Write $D(k)=2^k-n(k,10)$ for the deficit. The finite values are on page 2. For $x=k-36\ge 0$ the formula is

$$
D(k)=8600+886x+60\binom{x}{2}+2\binom{x}{3}.
$$

Extrapolation to 35 tests misses by 29 columns. This completes the finite table preceding the cubic and addresses [Karpelevitch’s fixed-shore question](https://arxiv.org/pdf/2611.09076v2#page=8).

## Moving a label between the sets

If $n\ge m>1$ and $m\le 15$, any budget sufficient for $n\times m$ also suffices for $(n+1)\times(m-1)$. This extends the [previous range through ten rows](https://github.com/Cameron-Lyons/open-math-agents/tree/60367160fcedcc0232826c9a3557c91b75c71192/certificates/AdaptiveSearch) in [Conjecture 5.1](https://arxiv.org/pdf/2609.38489#page=9). The unrestricted conjecture remains open in this work.

At ten tests, fifteen rows admit at most 813 columns, while the plan for fourteen rows searches 814. The argument compares attainable and necessary deficits, so it does not require exact widths for eleven through fifteen rows at every budget.

## Using the files

Use Python 3.9 or newer with its standard library. No network access, optimization software or third-party packages are required.

```sh
python3 -B ten.py 10
python3 -B ten.py --width 899
python3 -B ten.py --check
python3 -B verify.py --ten
python3 -B verify.py
```

The first command gives the maximum width and an optimal first test. The second finds the minimum budget and gives an opening at its maximum width. To use that strategy on a smaller set, delete any surplus labels. The third checks the lookup functions. The fourth verifies the entire ten-row theorem including all the first-split exclusions. The last also verifies transfer. Allow several minutes for the full calculation. A successful run ends with `All checks passed.`

The proof is computer-assisted. Discovery used numerical optimization. The standalone verifier uses exact integer arithmetic and reads the following records.

* [core.py](core.py) gives the fixed-height inputs, the star bound, and the two projection recurrences. [upper.py](upper.py) constructs the integer lower bounds and checks the [exclusions](proofs/10-10.json.gz). It needs no previously computed table of weights.
* [positive.py](positive.py) follows all three possible answers recursively. [plans/10.json](plans/10.json) supplies one strategy per budget from 10 to 35. [opening.py](opening.py) rules out the other first row counts.
* [curve.py](curve.py) verifies the simultaneous polynomial induction and all polynomial strategies, including [the ten-row strategy](formulas/ten.json). The checks apply to infinite intervals.
* [transfer.py](transfer.py) checks the comparisons from two through fifteen rows. Page 13 describes the file formats, including the different child orders used for constructions and exclusions.

## Inputs and reproduction

The input widths in [bounds.txt](bounds.txt) use [Karpelevitch, Appendix C.1](https://arxiv.org/pdf/2609.38489) through eight tests and the [nine-test frontier and verifier](https://github.com/Cameron-Lyons/open-math-agents/tree/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier) at nine. The fixed-shore continuations through eight rows are from [Supplement S1](https://arxiv.org/pdf/2611.09076v2#page=10). The star leaves use the sufficiency theorem for at most sixteen stars in [Appendix A.2](https://arxiv.org/pdf/2609.38284v2). These earlier results are inputs to the proof.

To typeset the paper, run `typst compile typeset/Proof.typ Proof.pdf` with Typst installed. [SHA256SUMS](SHA256SUMS) covers the other files. The repository [license](LICENSE) and [notice](NOTICE) are included.

