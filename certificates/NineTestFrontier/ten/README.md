# Ten tests for two equal populations

[Proof, 13 pages](Square.pdf) · [843 instructions](square162.txt) · [Replay](labels.py) · [Upper bound](upper.cpp) · [Verification output](verification.txt)

Each of two disjoint groups of the same size contains one defective item. A test chooses any subset of the combined population and reports the number of defectives selected. The next test may use all previous replies.

**The largest common size searchable in ten tests is 162.** The first test selects 70 labels on the left and 64 on the right. All 26,244 possible pairs lead to different leaves within ten tests. The impossibility proof for a common size of 163 uses integer inequalities and enumeration. It requires just eleven nine-test exclusions, which the full checker derives from smaller budgets.

## Run the search

Labels on each side start at 1. Use Python 3.9 or newer. From this directory run

```sh
python3 -B labels.py
python3 -B labels.py --hidden 10 25
python3 -B labels.py --answers 11
```

The second command gives the reply word `2201212111`. The third shows which labels to select after two replies of 1. The empty prefix `--answers ""` gives the opening query. Each command also checks the full strategy.

## Verify both bounds

The upper bound needs a C++17 compiler. Set `CXX` to its path if it is not named `c++`. All programs run offline with the standard libraries.

```sh
python3 -B check.py
python3 -B check.py --full --jobs 3
```

The first command takes the earlier upper bounds in [bounds.txt](bounds.txt) as inputs, replays the construction and excludes the next square. The second command establishes the earlier upper bounds as well. It takes substantially longer. Omit `--jobs 3` to run one earlier exclusion at a time. The option `--earlier` checks just the inputs.

The main verifier considers every first cut that passes its necessary conditions. After two mixed replies it has 1,735 distinct lists of four rectangles. It checks 3,099,393 cuts passing the seven-test price inequalities. A search that reaches its work limit keeps the case open. A single list left unresolved stops the proof.

## Scope and sources

[Karpelevitch, §3.3](https://arxiv.org/pdf/2609.38489#page=5) discusses the nine-test boundary and the square of side 94. This result gives the next square threshold. Unequal sides can have a larger product. See [damred’s construction](https://github.com/lefttosolve2/open-math-agents/pull/303898) for 192 by 137.

The proof uses the price method from the [eleven-test calculation](https://github.com/Cameron-Lyons/open-math-agents/tree/c21c9fab9729c519dda9653684ed76c026e72a57/certificates/ElevenTests). The [Typst source](typeset/Square.typ), the integer starting prices and all earlier checks are included here.
