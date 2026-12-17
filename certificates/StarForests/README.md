# The dyadic support boundary for searching a star forest

[Main paper, 77 pages](proof.pdf) · [Nine-test companion, 12 pages](nine/nine.pdf) · [Original question](https://arxiv.org/pdf/2609.38284v2#page=18)

This is a proposed computer-assisted proof of Fedor Karpelevitch’s Conjecture 6.1. It was prepared by OpenAI Codex for Cameron-Lyons. The mathematical argument is available for review. The finite checks and four Lean supplements cover the portions identified below.

A test reports how many endpoints of the hidden edge lie in a chosen set of vertices. For a disjoint union of stars, write the numbers of leaves in decreasing order as $w_1,\ldots,w_n$. Aigner’s necessary condition at budget $k$ is

$$
\sum_{i=1}^s w_i\le\sum_{j=0}^k\binom{k}{j}\min\{s,2^j\}
\qquad(1\le s\le n).
$$

Let $B(k)$ be the largest support size through which this condition guarantees an adaptive search in at most $k$ tests. Let $K(n)$ be the least nonnegative budget from which the condition suffices at every budget for at most $n$ stars.

## Results and dependencies

The [main paper](proof.pdf) proves sufficiency through $2^{\lfloor k/2\rfloor+1}$ stars for every $k\ge10$. Its proof treats all lists of integer widths, including slack at every internal prefix. The upper bounds, alternating first cuts and listed small cases are results of [Karpelevitch](https://arxiv.org/abs/2609.38284). The [companion](nine/nine.pdf) proves the separate nine-test converse on 62 stars. The main paper is independent of that converse.

| Tests $k$ | $B(k)$ | Source |
| --- | ---: | --- |
| 0 through 5 | Unbounded | Karpelevitch, Theorem 1.1 |
| 6 | 29 | Karpelevitch, Theorem 1.3 |
| 7 | 31 | Karpelevitch, Theorem 1.3 |
| 8 | 32 | Karpelevitch, Theorem 1.3 |
| 9 | 62 | Companion and Karpelevitch, Appendix A.6 |
| $k\ge10$ | $2^{\lfloor k/2\rfloor+1}$ | Main paper and Karpelevitch, Theorem 4.1 |

Consequently $K(n)$ equals 0 through 29 stars, 7 for 30 and 31 stars, 8 for 32 stars, and 9 for 33 through 62 stars. For all $n\ge63$ it equals $2\lceil\log_2 n\rceil-2$.

## How to read the induction

1. Section 1 explains why even budgets suffice. Appendix A supplies the 64, 128 and 256 star cases by finite schedules and integer flows.
2. Sections 2–5 cover the main case from 512 stars onward. They temporarily combine two centres in the mixed child and then distinguish the copies using the pattern of pure answers.
3. Sections 6–9 give a second construction. They extend a saturated search on an initial segment and round the choices for all children in a single network.
4. Sections 10–12 verify the remaining cases listed at the end of Section 5. Section 13 derives the exact boundary.

## Check the three starting cases

From this directory run the following with a C++17 compiler. No external library is needed.

```sh
c++ -O3 -std=c++17 blocks.cpp -o blocks
./blocks < schedule.txt
```

The expected output is

```text
OK 64 masks 8 paths 9 cells 23 blocks 1364
OK 128 masks 24 paths 25 cells 111 blocks 5460
OK 256 masks 25 paths 80 cells 647 blocks 21844
```

The input is also printed on pages 76–77. [The C++ checker](blocks.cpp) combines layers having the same step and cell. [The independent Python verifier](replay.py) traces each label through actual answer words, constructs the flow in the opposite direction, keeps the layers separate and verifies the primal solution on each network. It also includes the step at 1. This gives one additional block at each size, for 28,671 checks in all.

With Python 3.10 or later, [check.py](check.py) builds the C++ program in a temporary directory, checks its output and verifies that reversing the first mask’s low bit makes the checker reject the data. It also checks the saved axiom reports. Optional flags are independent.

```sh
python3 -B check.py
python3 -B check.py --pdf --second --lean /path/to/prepared/lake/project
```

- `--pdf` uses PyMuPDF to recover all 60 lines from the last two pages and check them against [schedule.txt](schedule.txt). It runs the C++ tests on that recovered input.
- `--second` requires NumPy and SciPy for the separate verifier.
- `--lean` takes a Lake project with Mathlib already built. The recorded environment is Lean 4.33.1 with Mathlib [0df444a3](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474).

## Scope of the Lean checks

| File | What the proofs check |
| --- | --- |
| [TwoPrefix.lean](TwoPrefix.lean) | The full two-prefix rank inequality in Section 2, in integer units and with the Pascal expansion of the rank |
| [Chords.lean](Chords.lean) | The crossing bounds in Section 4 given the endpoint inequalities for the chords |
| [PairAllocation.lean](PairAllocation.lean) | Both directions of the interval feasibility criterion used in Lemma 9.1 |
| [Excess.lean](Excess.lean) | The uniform numerical estimates and parity bounds in Section 11 from the displayed scalar hypotheses |

There are [25 axiom reports](axioms.txt). The full induction, search constructions and connection between the finite networks and the theorem are written proofs. No end-to-end Lean formalization or peer review is claimed.

## Nine tests

Run `python3 -B nine/nine.py` with assertions enabled. This separate computation uses the Python standard library and three schedules. It should print

```text
1300 257 2
1300 1855 566
1300 336 10
OK 62 6947 4226 2234
```

The [companion paper](nine/nine.pdf) explains the exceptional sets and the last integer comparison. Its earlier [research-board notes](https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2769209) give the proof and program.

## Sources

The Typst inputs are [proof.typ](proof.typ) with [style.typ](style.typ) and [nine/nine.typ](nine/nine.typ) with [its style](nine/style.typ). Both PDFs were built with Typst 0.15.2. File digests are in [SHA256SUMS](SHA256SUMS).
