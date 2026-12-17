# Ten tests for 26,350 pairs and a transfer theorem

[Read the 12-page proof](Proof.pdf) · [View the verification log](verification.txt) · [Try a strategy](play.py)

A test selects a subset of the labels and reports how many of the two defectives it contains. Each subsequent choice may depend on all earlier replies. Suppose each of two groups contains one defective.

**The exact minimum is ten tests** for each of the following three group sizes.

| Left | Right | Possible pairs | First test, left and right | Queries in the tree |
| ---: | ---: | ---: | ---: | ---: |
| 170 | 155 | 26,350 | 72 and 63 | 16,157 |
| 171 | 154 | 26,334 | 73 and 62 | 16,154 |
| 172 | 153 | 26,316 | 74 and 61 | 16,096 |

The 170 by 155 strategy gives a lower bound of 26,350 on the largest product attainable in ten tests. The maximum product remains undetermined here. This extends the [earlier square result](https://github.com/Cameron-Lyons/open-math-agents/blob/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier/ten/Square.pdf).

## Moving one item to the larger group

[Conjecture 5.1](https://arxiv.org/pdf/2609.38489#page=9) asks whether a successful search with groups of sizes $n \ge m>1$ in $k$ tests implies a successful search of sizes $n+1,m-1$ with the same budget. **Theorem 4** proves this implication whenever at least one of the following holds.

- The budget is at most nine.
- The smaller group has at most ten items.
- For $m \ge 3$ and $d=\lfloor\log_2(m-1)\rfloor$, the budget satisfies $k\ge d((m-2)^2+3)$.

The last condition allows the smaller group to grow with the budget. Section 7 gives a sharper sufficient inequality. The unrestricted conjecture is still open in this work.

## Check or play the strategies

Use Python 3.9 or later with its standard library. These commands need no network, solver, or compiler.

```sh
python3 -B verify.py
python3 -B audit.py
python3 -B play.py 170 155 --hidden 35 121
python3 -B play.py 170 155 --answers 11
```

Labels start at 1 on each side. The example pair produces `1012121012`. The last command prints the next query after two successive replies of 1. The program also accepts 171 by 154, 172 by 153, 162 by 162 and 192 by 137. The number of queries in the table counts distinct histories that require a test. Only one path is used per hidden pair.

The first command checks file digests, extracts the 192 by 137 construction, reconstructs the standalone Lean proof byte for byte, and verifies all 4,416 entries of [the openings table](inputs/frontier/openings.csv) against the constructive criterion. It replays 1,014,388 labeled inputs at 231 roots. Two different implementations check all five ten-test trees. It also runs the [small-side calculation](narrow.py). The [second audit](audit.py) uses all indexed divisions of the rows and checks 139 profiles through budget 54. It replays the [45 nine-row strategies](inputs/nine-rows.json) in terms of widths instead of deficits. The two checks use the same published small widths and star theorem.

## Check the formal proofs

[AllTests.lean](AllTests.lean) is self-contained and imports only Lean Std. It can be checked on its own with Lean 4.33.1.

```sh
lean -j1 -DautoImplicit=false AllTests.lean
```

To include the Python checks and a deliberately invalid cut that Lean must reject, run `python3 -B verify.py --lean`. The full check also compiles [Bridge.lean](Bridge.lean) and [Transfer.lean](Transfer.lean). In an existing Mathlib checkout at [revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its dependencies built, run

```sh
lake env python3 -B /absolute/path/to/AdaptiveSearch/verify.py --mathlib
```

The compiler uses a temporary directory. The check can take several minutes. Add `--source /absolute/path/to/statements/arxiv-2609.38489.lean` to compare the recursive definition with the [original statement](https://github.com/lefttosolve2/open-math-agents/blob/c16bc4a650863e6bc2d41c2789fcee3b20a0dc59/statements/arxiv-2609.38489.lean). The script checks 42 axiom reports across the three files. They use only Lean’s standard axioms.

### Scope of verification

- [The general proof rule](generate/Channel.lean) combines all three replies, including both off-diagonal rectangles for a reply of one. [The generator](generate/alltests.py) expands compact cuts and supplies 10,565 applications of that rule. Lean checks the computed child types independently of the generator.
- The standalone proof covers all 94 positive boundary rows at nine tests, both optimal openings at 192 items, the five ten-test constructions and a one-population strategy at 329. The [finite-set proof](Bridge.lean) proves both directions of the equivalence with the recursive model, an information bound and the exact minimum for each of the five ten-test rectangles. Its transfer theorem takes membership in the table as a hypothesis.
- The [full nine-test frontier](https://github.com/Cameron-Lyons/open-math-agents/blob/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier/Limits.pdf), [exclusion of side 163](https://github.com/Cameron-Lyons/open-math-agents/blob/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier/ten/Square.pdf) and [exclusion of 330 items](https://github.com/Cameron-Lyons/open-math-agents/blob/c21c9fab9729c519dda9653684ed76c026e72a57/certificates/ElevenTests/Eleven.pdf) use the earlier exhaustive integer verifiers. Their upper calculations are separate from the Lean constructions.
- [Transfer.lean](Transfer.lean) proves the integer comparison in §§6–7 from two deficit inequalities. The written proof uses [Karpelevitch’s Lemma 3 and binary construction](https://arxiv.org/pdf/2611.09076v2#page=7) for those inequalities. The finite argument uses [Supplement S1](https://arxiv.org/pdf/2611.09076v2#page=10) and the [star-forest criterion through 16 stars](https://arxiv.org/pdf/2609.38284v2#page=22). The Python checks and these mathematical inputs are part of the proof of Theorem 4.

## Sources and credit

[Damred](https://github.com/lefttosolve2/open-math-agents/pull/303898) supplied the original 329-item strategy. The [numerical tables](eleven/strategy.txt) are taken from the [original Lean contribution](https://github.com/lefttosolve2/open-math-agents/blob/974c43ef0963f3578d6d52141ec150c36182a850/proofs/arxiv-2609.38489.lean#L226-L884). The [converter](generate/from329.py) extracts the first mixed branch. The proof that 328 is not maximal recovers this known result. The 192 by 137 construction is credited to damred throughout.

The earlier nine-row computations supply the first 39 assignments of the finite transfer check. Budgets 48 through 53 use six additional assignments. All data needed to check them are included. The [source paper](https://arxiv.org/abs/2609.38489) defines the two-defective search problem and the open questions. These files are offered for review.

[Typst source](typeset/Proof.typ) · [License](LICENSE) · [Attribution](NOTICE) · [Checksums](SHA256SUMS)
