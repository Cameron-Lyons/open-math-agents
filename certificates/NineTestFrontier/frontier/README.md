# How many pairs can nine tests identify?

[Read the proof](../Limits.pdf) · [Boundary table](boundary.csv) · [Use a strategy](solve.py) · [One-population table](openings.csv)

One item is hidden on each of two disjoint sides. A query selects a subset of the items and returns the number of hidden items in it. Later queries may depend on previous replies.

**Nine queries suffice exactly when the smaller side has size $b\le94$ and the larger side has size at most $w_b$ in [the table](boundary.csv).** The largest rectangle by area is 98 by 92, with 9,016 candidate pairs. There are 32,500 feasible ordered pairs of positive side sizes. For example a side of 18 permits up to 332 items opposite it. If one side has 330 items, the maximum partner has size 18.

This completes the table described in [Fedor Karpelevitch’s paper, §3.3](https://arxiv.org/pdf/2609.38489#page=5). The upper and lower checks establish all earlier rectangle values through eight tests as well. The calculations also recover the maximum size of a single population through ten tests and determine every optimal first division through that budget. The eleven-test maximum for one population is a separate question.

## Look up an answer or run a test

Run the commands from this folder with Python 3.9 or later. The Python programs use the standard library. All verification is offline.

```sh
python3 -B solve.py 18
python3 -B solve.py 95 95
python3 -B solve.py 19 325 --hidden 10 25
python3 -B solve.py 98 92 --answers 120
```

In the last example, 360 pairs remain after the replies 1, 2 and 0. Test 4 selects items 59 through 68 from A and 12 through 17 from B. Each side starts at label 1. For a new search, give both sizes without options, then supply the replies so far with `--answers`. A strategy restricted to fewer labels can stop as soon as only one pair remains.

## Reproduce the result

```sh
python3 -B confirm.py --quick
python3 -B confirm.py --jobs 4
```

The first command checks the archived public entries, the first-cut counts and the positive strategies, including the earlier rectangles. The second also derives the earlier upper bounds, verifies the compact instructions and runs all nine-test exclusions. Use a C++17 compiler named `c++` or set `CXX` to the compiler path. Omit `--jobs 4` for one process at a time. The four processes can use several gigabytes in total. The exclusions are substantially slower than the strategy checks.

- Add `--shore 18` or any size from 1 through 95 to select one case. For 95 the program checks the square obstruction and the transposed 95 by 94 strategy.
- Add `--counts` to use the original first pass where intermediate list counts were reported. The default adds inequalities to rule out branches earlier. Both methods generate the full set of remaining groups themselves.
- The optional `--both` adds the separate direct verifier for the cases outside `GROUPED`. Use `--slow-reference` to add its more expensive recursion for the `GROUPED` cases. These optional checks can take many hours.

[records.py](records.py) lists the 83 new adjacent pairs of bounds for fixed sides 10 through 92 and three other strategies. Together with the nine short-side strategies there are 95 labeled trees, including an extra 110 by 81 example. Their replays cover 709,992 pairs. The [archived notes](notes.json) preserve the submitted texts and identifiers. The [live board](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2733813) may display only recent entries.

## Optimal first tests in a single population

When the defectives can be anywhere among 192 items, precisely two first divisions allow a ten-test strategy up to complementation. They are 112 plus 80 and 111 plus 81. In a pure outcome use a nine-test strategy on the indicated part. In a mixed outcome use the corresponding boundary rectangle.

[openings.csv](openings.csv) lists all 4,416 optimal first divisions for sizes from 3 through 192, up to complementation. For two items no test is needed. [previous.txt](previous.txt) supplies 2,693 cut instructions for all 131 earlier rectangle boundaries. [openings.py](openings.py) reconstructs the strategies and checks actual memberships. Its full replay covers 34,794,331 hidden pairs counted across all the first divisions.

```sh
python3 -B openings.py --all
python3 -B openings.py --show 192 81
```

The second command prints the ten-test tree that starts with the last 81 items, using labels 1 through 192. Find `root`, perform the query, append a reply digit and continue until the reply history has no further query. Histories that cannot occur may be present because strategies on larger parts have been restricted to fewer labels.

## Checks of previously reported values

We checked the upper end of [§3.3](https://arxiv.org/pdf/2609.38489#page=5) separately from the new entries. Use `--shore 93`, `--shore 94` or `--shore 95`. Each check uses the two-pass verifier and the corresponding labeled strategy. Add `--counts` for the original list counts below. Equal sides in the last exclusion also allow exchanging the two populations.

| Attainable | Excluded | Ordered cuts | Different first mixed lists | Lists at six tests | Surviving lists |
| --- | --- | ---: | ---: | ---: | ---: |
| 96 × 93 | 97 × 93 | 552 | 276 | 142 | 0 |
| 95 × 94 | 96 × 94 | 553 | 277 | 24 | 0 |
| 94 × 95 | 95 × 95 | 552 | 146 | 1 | 0 |

## Derive the earlier upper bounds

The verifier reads the three copies of the rectangle table as data and checks they agree. Run `python3 -B confirm.py --through-eight` to establish the needed bounds in increasing order of budget, beginning at zero. This is also part of the full check. The [C++ driver](early8.cpp) runs 130 exclusions with 4,758 possible first cuts and 27,108 distinct six-test lists. Each rejection uses only previously checked rectangle bounds. The earlier witnesses also realize every entry in this table. Their 131 replays cover 172,848 labeled pairs.

## The first nine values

For one through nine items on the smaller side the maximum other side has size 512, 511, 503, 496, 481, 473, 457, 447 and 432 respectively. The first eight agree with [Karpelevitch](https://arxiv.org/pdf/2611.09076v2#page=10). The ninth was [reported separately](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2728443).

Run `python3 -B confirm.py --shore 9` to verify the ninth strategy and derive the short upper table for zero through nine tests. The same upper check runs for any selection from one through nine. Use `python3 -B shortshore.py` for just the exclusions. The full labeled replay of the nine strategies covers 20,933 pairs.

## Read a strategy

For instance, the [98 by 92 strategy](strategy98.txt) begins by choosing 42 and 37 items from the two sides. Every line starts with the remaining budget. Each group of four integers that follows describes one nonunit rectangle and gives its two sizes and the number of labels chosen on each side. Rectangles are transposed as needed to put the larger side first. Order components by increasing pair of dimensions and match them with the corresponding groups. Equal dimensions cause no ambiguity since any matching of them is valid.

From each side take the specified number of initial labels. Each rectangle contributes the following parts.

| Answer | Pairs left |
| --- | --- |
| 0 | Both endpoints are outside the selected subsets. |
| 1 | Exactly one endpoint belongs to its selected subset. This gives two disjoint rectangles. |
| 2 | Both endpoints belong to their selected subsets. |

Unit pairs go independently to children with available capacity, in answer order 0, 1, 2. This is valid by the argument on page 2 of the proof. A history with at most one remaining pair needs no further query.

```sh
python3 -B replay.py --shore 92 --queries
```

[replay.py](replay.py) produces one subset of actual labels per internal history. The first side has labels 0 through 97 and the second has 98 through 189 in this example. At `root`, count how many of the two hidden labels belong to the printed set. Append this digit to the history and consult the corresponding line until the history is terminal. The program verifies every pair by membership tests alone. This check does not use a frontier table.

## The negative certificates

[The published verifier](audit.cpp) and [the weight file](digits) are reconstructed exactly from parts 2 through 4 of [the first submission](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2733813). With no changes the case is 113 by 80.

```sh
c++ -std=c++17 -O3 audit.cpp -o audit
./audit < digits
```

Expect `Leaves 5616` and `Ordered cuts 528 remaining 0`. The code requires that every component fit [Table C.1](https://arxiv.org/pdf/2609.38489#page=15) at the current budget, a published theorem used in the negative argument. The proof derives new inequalities from the 5,616 three-test configurations and the supplied integer weights. It develops [ilpoli’s weighted history construction in note 2431521](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2431520). No optimization result is assumed. Every cap is derived independently of the method used to find the weights.

For other cases the optional direct check in [confirm.py](confirm.py) changes the width and shore in the published source. For the cases in `DEEP`, it also checks the mixed child at seven tests by replacing `(k==7||pass(h,z))` with `pass(h,z)`. Discarding a child is a relaxation, so either version proves exclusion when every possible first cut fails. At five and fewer tests the same procedure searches all children. The [positive ending](positive-tail.cpp) uses this fact to check the short positive certificates.

The entries in `EXTRA` use the [96 additional vectors](extra96) from [public note 2766364](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2766363) for the upper bound. [confirm.py](confirm.py) appends them to the original 64 vectors, changes the two loop bounds to 160 and the two level-three dimensions to 161. Every new cap is computed on the same 5,616 lists. The positive verifier always uses the original 64 vectors. The 273 by 26 exclusion leaves 170 first mixed states, then 7,671 distinct seven-test states and ultimately zero survivors.

[The two-stage verifier](census.cpp) uses a separate multiset recursion. At eight tests it checks necessary prices on all children and recurses on the mixed child. At seven, it retains the mixed list whenever both pure siblings pass. Every retained six-test list must be rejected. The small [check.cpp](check.cpp) also contains the earlier upper table. The driver checks all three copies for agreement.

### Larger exclusions

The table below gives the original counts. Its last column identifies the corresponding research note. The programs use integer arithmetic to check the base bounds, propagate every price, enumerate each first cut and establish the failure of every surviving group. No optimizer is used in verification.

| Attainable | Excluded | Ordered cuts | Distinct mixed states | Six-test lists | Groups | Surviving groups | Certificate |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| 265 × 27 | 266 × 27 | 356 | 178 | 6,328 | 3,998 | 0 | [note 2775130](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2775129) |
| 285 × 24 | 286 × 24 | 325 | 163 | 36,595 | 25,143 | 0 | [note 2775130](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2775129) |
| 293 × 23 | 294 × 23 | 302 | 151 | 7,495 | 4,881 | 0 | [note 2782365](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2782364) |
| 300 × 22 | 301 × 22 | 296 | 148 | 105,357 | 52,738 | 0 | [note 2775130](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2775129) |
| 308 × 21 | 309 × 21 | 280 | 140 | 271,007 | 138,814 | 0 | [note 2787206](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787205) |
| 317 × 20 | 318 × 20 | 265 | 133 | 134,419 | 88,843 | 0 | [note 2787206](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787205) |
| 325 × 19 | 326 × 19 | 252 | 126 | 422,509 | 213,499 | 0 | [note 2790393](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2790392) |
| 332 × 18 | 333 × 18 | 260 | 130 | 5,662,290 | 2,549,547 | 0 | [note 2790393](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2790392) |
| 342 × 17 | 343 × 17 | 236 | 118 | 1,708,057 | 829,346 | 0 | [note 2788092](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2788091) |
| 351 × 16 | 352 × 16 | 231 | 116 | 2,786,730 | 1,140,482 | 0 | [note 2788092](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2788091) |
| 361 × 15 | 362 × 15 | 212 | 106 | 1,843,975 | 894,916 | 0 | [note 2788092](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2788091) |
| 372 × 14 | 373 × 14 | 196 | 98 | 823,195 | 383,831 | 0 | [note 2780207](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2780206) |
| 384 × 13 | 385 × 13 | 168 | 84 | 257,496 | 140,077 | 0 | [note 2787128](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787127) |
| 394 × 12 | 395 × 12 | 164 | 82 | 540,291 | 177,648 | 0 | [note 2787128](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787127) |
| 406 × 11 | 407 × 11 | 144 | 72 | 324,935 | 88,225 | 0 | [note 2787128](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787127) |
| 419 × 10 | 420 × 10 | 123 | 62 | 269,833 | 45,559 | 0 | [note 2786211](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2786210) |

The quick check recalculates the ordered cuts and distinct mixed states and compares the reported counts to the note. The full check with `--counts` regenerates the lists and groups. In the default run, for example, 333 by 18 has only 2,371 lists in 2,188 groups after additional filtering. The number of first cuts and the final decisions are unchanged.

### Combining six-test cases

The program [grouped.cpp](grouped.cpp) computes its own group keys. Only the price arrays are external inputs. Each of [bigger.txt](bigger.txt), [prime6](prime6) and [focus.txt](focus.txt) gives a family count followed by 16 rows per family with 18 nonnegative integers each. The initial pass uses 28 families plus the first 30 families of `focus.txt`, except with `--counts` when it uses just the first 28 from `bigger.txt`. The group check uses all three files. To isolate one upper-bound computation, run

```sh
c++ -std=c++17 -O3 grouped.cpp -o grouped
./grouped bigger.txt prime6 333 18 focus.txt
```

The program prints `EXCLUDED 333 x 18 in nine tests` only after checking every generated group. Append `--counts` for the longer original enumeration. When invoking it directly, first run `python3 -B confirm.py --through-eight` to check the smaller rectangle bounds used by the program.

Keep the full multiset of rectangles with both sides greater than one. Of the remaining stars retain only the count $r$ and sum $S$ of the lengths after removing isolated edges. Each star contributes complementary pieces on mixed and on one pure answer. Thus for some $0\le t\le r$ the two pure lists and mixed list must accept total additional length at least $S$ on $t,r-t,r$ stars respectively. Allowing the three lists to choose lengths independently enlarges the search.

For each such list test a proposed total by enumerating nonincreasing parts of size at most 32 and applying the five-test checker. A failed necessary test at that total also excludes larger totals by deletion. Only upper bounds are needed in the binary searches. Before enumerating partitions the checker uses minimum possible charges for stars with at least the proposed length. The valid price pair with the least proportional slack is used to order the cuts. Only exact inequalities and recursive exclusions can discard a choice.

### Extending the checks beyond 256

When the candidate size exceeds 256, each piece of that side must have at most 256 items. It is opposite a nonempty part of the other side in at least one child. Even with the second item fixed, eight binary choices cannot distinguish more items. The initial loop therefore runs from `max(0,a-256)` through `min(256,a)`. This also keeps every child lookup inside the eight-test table.

In [note 2755231](range40a.txt) the 203 by 40 and 260 by 28 records each specify one additional query at five tests. The checker recognizes these multisets after sorting and dropping isolated edges. The 332 by 18 and 325 by 19 records in [note 2790393](row1819.txt) likewise give one additional query each. At these four nodes it reads the supplied cut, checks both counts on every rectangle, and verifies all three resulting four-test children. The other five-test nodes use the original exhaustive recursion. The full replay needs no special cases.

The second verifier rounds normalized costs down before charging them to a common integer budget. Its optional table of bounds for the remaining components uses one chosen inequality. For each component subtract its minimum charge in that inequality and round the excess down to a multiple of a bin size. Sum these rounded excesses over the remaining components. Every admissible continuation has such a sum at most the remaining slack above the sum of the minima. Minimizing each other cost separately under this relaxed restriction gives lower bounds for the total cost, even if different continuations realize the different minima.

Both implementations perform the proof calculations with integers. The reported CPU times serve only as diagnostics. There are no timeouts or heuristic search limits in the verification code.

The labeled replay checks the constructions directly and does not depend on the correctness of either C++ implementation.

### A further necessary condition at five tests

The function `AppendBound` in [census.cpp](census.cpp) applies the same argument to each prefix of the star lengths in descending order. It applies to two through eight stars accompanied by at most two nonstars. Fix a cut of all the nonstars, including their pure orientations. For every prefix of length $j$, try every assignment count $0\le t\le j$ and check whether the sum of three capacities at four tests can cover the total length in the prefix. A feasible test must pass every prefix by deletion.

For the four-test capacities enumerate cuts of the base rectangles. For each such cut bound the appendable total by maximizing the corresponding sum of three capacities at three tests. Compute the last capacities by repeatedly appending a star of length zero through eight in the transition table. At each step bound the total additional area by the unused volume. Defining `NO_STAR_BOUND` at compile time disables this shortcut. The cache stores full integer keys with rectangle digits in bases 60, 180 and 540 for four, five and six tests. A cache miss causes recomputation.
