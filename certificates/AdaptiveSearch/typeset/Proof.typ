#import "style.typ": body, result, teal, muted, ink, rule
#let paper = "https://arxiv.org/pdf/2609.38489"
#let method = "https://github.com/Cameron-Lyons/open-math-agents/tree/3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier"
#let dm = "https://github.com/lefttosolve2/open-math-agents/pull/303898"
#let fm = "https://github.com/lefttosolve2/open-math-agents/blob/c16bc4a650863e6bc2d41c2789fcee3b20a0dc59/statements/arxiv-2609.38489.lean"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:8pt,y:5pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Ten tests for 26,350 pairs and a transfer theorem",number:"2609.38489",running:"Adaptive search",field:"Quantitative group testing",source:paper,written:method)
#set text(size:14.25pt)
#set par(leading:.72em,spacing:1em)
#show raw: set text(size:10.4pt)
#show math.equation.where(block:true): set block(above:.67em,below:.67em)

= Ten tests for 26,350 pairs

Two disjoint groups each contain one defective item. A test selects a subset of the combined population and returns the number of defectives selected. Each new subset may depend on the preceding replies. Write $M(a,b)$ for the least number of tests sufficient in the worst case when the groups have sizes $a$ and $b$.

#result[
*Theorem 1.* The three problems below each require exactly ten tests.
$ M(170,155) = M(171,154) = M(172,153) = 10. $
The first case distinguishes *26,350* pairs. In particular, the largest product attainable in ten tests is at least 26,350.
]

The table gives the number of items selected on each side in the first test. The last column counts the histories at which a query is needed. A single run uses at most ten of those queries.

#tbl((auto,)*4,
 [Group sizes],[Possible pairs],[First test],[Queries in tree],
 [$170 times 155$],[26,350],[$72 + 63$],[16,157],
 [$171 times 154$],[26,334],[$73 + 62$],[16,154],
 [$172 times 153$],[26,316],[$74 + 61$],[16,096],
 [$192 times 137$],[26,304],[$107 + 84$],[15,409],
 [$162 times 162$],[26,244],[$70 + 64$],[16,129])

The last two rows come from #link(dm)[damred’s 329-item strategy] and the #link(method+"/ten")[earlier square calculation]. All five rows have more than $3^9 = 19,683$ pairs. A strategy using at most nine tests has at most that many leaves, since every reply is 0, 1 or 2. Thus it remains to give ten-test strategies.

This note supplies the proof rule, the first cuts and complete machine-checkable proofs. The result concerns these particular rectangles. The largest possible product over all rectangles may be higher.

*Further result.* Sections 5–10 prove the antidiagonal transfer conjecture in three ranges, including all budgets through nine tests and all smaller groups of at most ten labels. We leave the unrestricted case open.

#pagebreak()
= 1. What a strategy must distinguish

Let $H$ be the list of replies so far. Give each label $x$ a function $f_x$ that returns 0 or 1 on every such list. At history $H$ the query consists of all labels with $f_x (H)=1$. If the hidden labels are $x$ and $y$, append
$ f_x (H) + f_y (H) $
to the history. After $k$ steps this produces a word $W_k (x,y)$ over the alphabet $0,1,2$. We can extend a strategy that stops early by querying the empty set.

#result[
*Lemma 2.* A family of candidate pairs is searchable in $k$ tests if and only if some family of label functions gives distinct words of length $k$ on those pairs.
]

*Proof.* Given the functions, issue their queries. At any history retain only pairs whose words have that prefix. After $k$ replies at most one pair remains. For the reverse direction, take a successful adaptive tree. Define the bit of each label at each internal history by its membership in the test there. Extend the functions by zero at any unused history. Two different candidates following the same word would end at the same leaf, which contradicts success. $square$

The #link(fm)[finite-set formulation] recursively filters all surviving two-element sets by the cardinality of their intersection with the chosen test. For distinct labels this cardinality is the sum of their two inclusion bits. The file #raw("Bridge.lean") proves Lemma 2 directly for that recursion. It also proves the two specializations used here.

- For one population of size $n$, the initial family consists of all unordered pairs of distinct labels. Represent each by its increasing order.
- For two groups of sizes $a,b$, use $a+b$ labels and keep the pairs meeting the last $b$ labels exactly once. Such a pair has one label from each group.

#block[The finite-set verification calls this second family #raw("cross a b").]

#pagebreak()
= 2. A rule for combining smaller searches

At a fixed history suppose the surviving pairs are a disjoint union of complete bipartite graphs. Call each graph a rectangle. Distinct rectangles have disjoint sets of labels. To solve the list, assign functions within each rectangle so that its pairs have distinct words and different rectangles use disjoint sets of words.

Split the two sides of a rectangle into groups of sizes $(a,b)$ and $(c,d)$, respectively. Select the groups of sizes $b$ and $d$. The three replies leave the following rectangles.

#tbl((auto,auto,auto),
  [Reply],[Remaining rectangles],[Number of pairs],
  [0],[$a times c$],[$a c$],
  [1],[$a times d$ and $b times c$],[$a d + b c$],
  [2],[$b times d$],[$b d$])

For each reply, collect the corresponding rectangles from *all* components. The two rectangles for reply 1 use disjoint labels. They must share the available suffix words without collisions.

#result[
*Lemma 3.* If each of the three resulting lists can be solved with $k$ further tests, the original list can be solved in $k+1$ tests.
]

*Proof.* Test the union of the selected groups. Once the reply is known, each remaining label belongs to at most one rectangle in that reply’s list. Use the prescribed continuation for that label in its rectangle. This gives one subset at every history, even when the rectangle containing the hidden pair is unknown. Two candidates with different first replies are separated immediately. Candidates with the same first reply have different suffixes by hypothesis. Lemma 2 gives the result. $square$

We may delete rectangles with an empty side, exchange sides and reorder the list. Each operation preserves a solution after relabeling. A list containing no pairs, or just one possible pair, needs no further information.

#pagebreak()
= 3. Inside the first construction

For $170 times 155$ select 72 labels of the first group and 63 of the second. The unselected groups have sizes 98 and 92. A reply of 0 leaves exactly the largest product in the earlier nine-test table. A reply of 1 leaves two rectangles that must be solved together.

#tbl((auto,auto,auto),
 [Reply],[Rectangles, larger side first],[Pairs],
 [0],[$98 times 92$],[9,016],
 [1],[$92 times 72$ and $98 times 63$],[12,798],
 [2],[$72 times 63$],[4,536])

After a reply of 1, select 28 and 24 labels from the first rectangle and 68 and 45 from the second. A further reply of 1 leaves

$ 45 times 30, quad 48 times 28, quad 64 times 24, quad 68 times 18. $

These contain 5,454 possible pairs in total. The next test selects $(26,16)$, $(20,13)$, $(15,4)$ and $(57,17)$ labels from the respective sides. Here are the successive counts. The first column lists replies *before* the next test.

#tbl((auto,)*5,
 [History],[Before],[Reply 0],[Reply 1],[Reply 2],
 [Empty],[26,350],[9,016],[12,798],[4,536],
 [1],[12,798],[3,612],[5,454],[3,732],
 [11],[5,454],[1,677],[2,072],[1,705],
 [111],[2,072],[673],[728],[671])

The cut tables specify every remaining choice by the number of tests left and the sorted dimensions of the components. Within a side any prescribed number of labels can be taken. For a reproducible example, the program #raw("play.py") takes the first labels in increasing order. Hidden labels 35 on the left and 121 on the right then produce the word #raw("1012121012").

#pagebreak()
= 4. Verifying every remaining cut

*Completion of the proof of Theorem 1.* The attachment #raw("AllTests.lean") gives the finite derivations. Each internal line names a list of rectangles, a budget and a list of cuts. It applies Lemma 3 to three preceding proofs. The child lists are computed from the cuts as in §2, with empty sides removed, larger sides first and the list sorted. The kernel checks that all three child types match, including multiplicities.

A single-pair component has two private labels, so its next reply can be chosen freely. The compact tables omit these components. When expanding the tables, the generator assigns each such pair to the first child with fewer than $3^k$ candidates, where $k$ tests will remain. This is only a way to propose cuts. Each singleton is present in the resulting proof and every child still requires its own proof.

The base cases admit an empty list or one unit rectangle. Induction over the derivations therefore gives solutions of the displayed sizes. The first three roots are named below. Their lower bounds follow by encoding the reply words as integers in $[0,3^k)$. Lemma 2 gives injectivity. This completes the proof. $square$

#tbl((auto,auto,auto),
 [Groups],[Construction],[Exact minimum],
 [$170 times 155$],[#raw("tests10_170_155")],[#raw("minimum170_155")],
 [$171 times 154$],[#raw("tests10_171_154")],[#raw("minimum171_154")],
 [$172 times 153$],[#raw("tests10_172_153")],[#raw("minimum172_153")])

== Independent check on labels

The program #raw("play.py") starts with the actual pairs. At each step it groups rows with the same set of possible partners and checks that different nonempty partner sets are disjoint. It reconstructs a single test, partitions the pairs by their replies and follows every hidden pair to a distinct leaf. A second program propagates rectangles with their labels directly.

#pagebreak()
= 5. Moving an item between groups

#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let forest = "https://arxiv.org/pdf/2609.38284v2"
For $n >= m > 1$, #link(paper+"#page=9")[Karpelevitch’s Conjecture 5.1] asks whether $M(n,m) <= k$ implies $M(n+1,m-1) <= k$. We give three ranges in which the implication holds. The third range permits $m$ to grow with $k$.

#result[
*Theorem 4.* Each of these conditions suffices for the implication.

+ $k <= 9$.
+ $m <= 10$.
+ $m >= 3$ and $k >= d ((m-2)^2+3)$, with $d = floor(log_2 (m-1))$.

These conditions need not hold simultaneously.
]

Write $N_k (m)$ for the greatest opposite side searchable with $m$ labels on one side. Set it to zero if no positive size works. Deleting labels preserves searchability, so when $N_k (m) >= m$ the desired conclusion is equivalent to $N_k (m-1) > N_k (m)$.

== Proof for budgets through nine

In the #link(method)[full boundary tables] write $w_b$ for the maximum larger side at smaller side $b$. Within each budget the entries strictly decrease. Thus $n <= w_m$ gives $n+1 <= w_m+1 <= w_(m-1)$. Repeating the step allows any positive number of moves less than $m$.

There are 22,950 triples $(k,n,m)$ in this range with $n >= m >= 2$ and a successful strategy. They allow 503,963 choices of a positive number of moves. The Lean theorem #raw("transferFinite") proves the conclusion from membership in the tables. The earlier exhaustive upper calculation ensures that no successful starting sizes lie outside them.

For example, at nine tests the widths at 92 and 91 are 98 and 99. Thus a transfer from $98 times 92$ to $99 times 91$ reaches the next boundary exactly. The argument requires no relation between the first queries of successive strategies.

#pagebreak()
= 6. Two estimates for the loss in width

Write $D_k (m)=2^k-N_k (m)$. Fixing the defective on one side leaves at most two possible replies per test, proving $D_k (m)>=0$. For $m>=3$ put
$ 2^d < m <= 2^(d+1), quad q=d+1, quad c=m-2^d, $
$ s=m-1-q, quad t=k-q, quad C_j (u)=binom(u,j). $
Here $s>=0$. Assume $k>=m-1$ and $k>=2q$. By #link(fixed+"#page=7")[Karpelevitch, Lemma 3], applied to a single block,
$ D_k (m) >= L(t-s), quad L(u)=sum_(j=0)^d (m-2^j) C_j (u). $

For the other direction the #link(fixed+"#page=7")[binary construction of §5.1] gives
$ D_k (m-1) <= G(t) = (c-1) C_d (t) + sum_(j=0)^(d-1) (2^q-2^j) C_j (t). $
We include the construction since we keep $q$ bits even when $m-1$ is exactly $2^d$.

Give the $m-1$ rows distinct $q$-bit labels. Partition the columns into $2^q$ groups labeled by all bit strings. In test $i$ select both row and column labels with bit $i$ equal to one. The answers determine at most one compatible column label for each row. Different surviving rows require different column labels, so the state is a disjoint union of stars.

Let $g(i)$ denote the $i$th largest width of #link(fixed+"#page=3")[Aigner’s searchable star list] for $t$ tests. Its deficit is $2^t-g(i)=sum_(2^j<i) C_j (t)$. Give the group complementary to row $i$ exactly $g(i)$ columns, numbering rows from one. Give every other group $g(2^d)$ columns. For $j<d$, the term $C_j (t)$ is lost by every group except the first $2^j$ designated ones. The term $C_d (t)$ is lost only by the $c-1$ ranks above $2^d$. This gives $G(t)$.

#pagebreak()
= 7. Comparing the two estimates

If all replies are 1 the remaining stars have the designated widths $g(1),dots,g(m-1)$. Any other feasible word fixes a bit of the row, leaving at most $2^d$ rows. For $i<=2^d$, at most $i-1$ column groups have width greater than $g(i)$. The sorted surviving widths therefore fit Aigner’s list. This proves the construction, including the case $c=1$.

Write $S=sum_(j=0)^(d-1) C_j (t)$ and $B=s(m-2)+2^q-m$. We have
$ L(t)+(2^q-m) S = G(t)+C_d (t). $
For $u<t$, Pascal’s identity gives
$ L(u+1)-L(u)=sum_(j=0)^(d-1) (m-2^(j+1)) C_j (u) <= (m-2)S. $
Consequently
$ L(t-s)-G(t) >= C_d (t)-B S. $

#result[
*Strict comparison.* If $d(B+2) <= t+1$ then $B S < C_d (t)$.
]

Indeed, for $0<=j<d$,
$ d(B+1)C_j (t) <= (t-j)C_j (t) = (j+1) C_(j+1) (t) <= d C_(j+1) (t). $
Summing and cancelling $d$ yields $(B+1)S <= S-1+C_d (t)$. The missing constant term gives the strict inequality.

Thus $k>=d(B+3)$ suffices under the two size assumptions in §6. Since $2^q-m<=m-2$ and $s<=m-3$, we have $B<=(m-2)^2$. Also $(m-2)^2+3>=m+1>=4$, so condition 3 ensures $k>=m-1$ and $k>=2q$. It follows that $D_k (m)>D_k (m-1)$, as required. The file #raw("Transfer.lean") verifies the integer comparison with the two deficit estimates as hypotheses.

#pagebreak()
= 8. A finite bound for the remaining budgets

It remains to consider $m<=10$. At $m=2$, #link(fixed+"#page=10")[Supplement S1] gives $N_k (1)=2^k$ and $N_k (2)=2^k-1$. For $3<=m<=10$ the first and third ranges leave only $9<=k<=200$. For $m<=8$ direct substitution in the same supplement gives the strict inequality at all these budgets. We describe the additional upper calculation needed at nine and ten rows.

Consider several label-disjoint rectangles with row counts $h=(h_1,dots,h_r)$ and widths $w_i$, allowing zero widths. With $v$ tests left define the total deficit $D=sum_i (2^v-w_i)$. Write
$ L_u (v)=sum_(j>=0) max(u-2^j,0) binom(v,j). $
We compute a lower bound $F_v (h)$ for $D$ by induction. This quantity depends only on the heights, so it also applies after deleting any collection of whole rectangles.

- The empty profile has bound zero. With no test left at most one pair can survive. This gives $r-1$ if some height is one and $r$ otherwise.
- On a single rectangle of height at most eight use the published deficit. For $r$ stars use the necessary bound $L_r (v)$.
- Giving each row its own copy of every column preserves any strategy. The resulting stars have total deficit $sum_i h_i (2^v-w_i) >= L_(sum_i h_i) (v)$. Each $2^v-w_i$ is nonnegative by the binary bound. Thus, writing $H=sum_i h_i$ and $h_"max" = max_i h_i$, we have $D>=ceil(frac(L_H (v), h_"max"))$.

For the remaining states take the maximum of this last bound and the recursive bound on the next page. The star inequalities and their use for copied columns are given in #link(fixed+"#page=3")[§2.2 of the fixed-shore paper].

#pagebreak()
= 9. Count each column group once

Fix a first test and split each height as $p_i+q_i=h_i$, with $p_i$ rows selected. The selected and unselected column groups have deficits $x_i,y_i$ relative to $2^(v-1)$. They sum to the original deficit of that rectangle. Each column group can appear on either of two replies. Omit entries with zero height.

#tbl((auto,auto,auto,auto),
 [Column group],[Reply 2],[Reply 1],[Reply 0],
 [Selected],[$(p_i,x_i)$],[$(q_i,x_i)$],[—],
 [Unselected],[—],[$(p_i,y_i)$],[$(q_i,y_i)$])

For each column group retain exactly one of its occurrences. In each reply the retained rectangles form a subfamily of the actual child, so each subfamily is searchable in $v-1$ tests. Let $H_2,H_1,H_0$ be their height lists. The three deficits add to $D$ with no repetition, giving
$ D >= F_(v-1) (H_2) + F_(v-1) (H_1) + F_(v-1) (H_0). $
Take the maximum over the choices of occurrences, then the minimum over all row divisions. This gives the recursive bound of §8. Permuting blocks of equal height changes neither the options nor their values. Repeated profiles need only be computed once.

For example, at ten tests the bound is 110 for ten rows. Hence the opposite side has size at most $1024-110=914$. For nine rows there is an explicit construction at 917. Any successful ten-row starting point therefore admits the transfer with room to spare.

The table records sample comparisons. Each column is a bound on a deficit.

#tbl((auto,)*5,
 [Tests],[9, lower],[8, upper],[10, lower],[9, upper],
 [9],[69],[65],[84],[80],
 [10],[96],[85],[110],[107],
 [11],[126],[110],[144],[137],
 [54],[20,980],[4,999],[35,360],[35,015])

#pagebreak()
= 10. Verifying the nine-row constructions

For budgets 9 through 53, the file #raw("inputs/nine-rows.json") supplies 45 explicit strategies. Each record contains a string of row choices and a list of integers. Read the first integer as the deficit of the root. At each internal node consume one digit $p_i$ and two integers $x_i,y_i$ for every current rectangle. Require
$ 0 <= p_i <= h_i, quad 0 <= x_i,y_i <= 2^(v-1), quad x_i+y_i = 2^v-w_i. $
Pass both occurrences of each column group to their actual children as in §9. Recurse in the order 2, 1, 0 and keep the inherited block order, with the selected rows first for each mixed pair of pieces.

At zero tests check that at most one edge survives. At a single rectangle of height at most eight use #link(fixed+"#page=10")[Supplement S1]. At a forest of stars check that for every subset of $u$ stars the sum of its deficits is at least $L_u (v)$. There are at most nine stars. The inequalities suffice by #link(forest+"#page=22")[Karpelevitch, Appendix A.2], which proves the converse through sixteen stars for all budgets.

The first 39 records use the row patterns from the earlier nine-row calculation. The remaining six reuse its last pattern with fresh integer assignments. The verification of these constructions is independent of their optimality.

At budgets 54 through 200 the four-bit construction of §6 for nine rows gives
$ D_k (9) <= 15 + 14t + 12 binom(t,2) + binom(t,3), quad t=k-4. $
For the lower bounds on the deficits at nine and ten rows the program uses §9 through budget 54 and the single-block estimate of §6 thereafter. For eight rows the exact published value is used throughout.

#result[
The minimum certified gap between the lower and upper deficit bounds is 4 at nine rows and 3 at ten rows. The program #raw("narrow.py") checks all 192 budgets in this range and verifies the 45 strategies. This proves condition 2 and completes Theorem 4. $square$
]

#pagebreak()
= 11. Scope and reproduction

The file #raw("AllTests.lean") checks 10,565 applications of the combination rule. Smaller rectangles inherit strategies by restriction. The table includes all 94 boundary cases for nine tests from the #link(method)[earlier calculation], all 131 earlier rows through eight tests, an extra nine-test example and the five ten-test cases. The independent replay covers 1,014,388 inputs across those 231 roots.

For one population, test a group of $b$ of the $a+b$ labels. Replies 0 and 2 lead to searches within one group. Reply 1 leads to the rectangle $a times b$. Combining these strategies proves feasibility of both $112+80$ and $111+81$ at 192 labels and the stated budgets for 4,416 first divisions through 192.

At 329 labels the first split is $137+192$. For reply 1 we use the cuts extracted from #link(dm)[damred’s construction]. This recovers the known counterexample to maximality of 328. The #link("https://github.com/Cameron-Lyons/open-math-agents/tree/c21c9fab9729c519dda9653684ed76c026e72a57/certificates/ElevenTests")[exclusion of 330] and the earlier frontier exclusions use separate integer verifiers. The Lean files here establish the constructions, their interpretation and the indicated information bounds.

== Reproducible checks

Run the following commands in the certificate folder. The first uses Python alone. The second adds Lean 4.33.1 and its standard library.

#raw("python3 -B verify.py\npython3 -B verify.py --lean",block:true)

The extra command #raw("python3 -B audit.py") repeats the small-side calculation with indexed row choices, checking all 139 profiles through budget 54 and replaying the strategies using widths in place of deficits.

For the full check, run #raw("verify.py --mathlib") under #raw("lake env python3 -B") in a matching Mathlib checkout. It compiles #raw("AllTests.lean") in temporary storage and checks #raw("Bridge.lean") against it. It checks the arithmetic in #raw("Transfer.lean") separately. The README pins the Mathlib revision. Verification needs no optimizer.

#text(size:11.6pt,fill:muted)[Background · F. Karpelevitch, #link(paper+"#page=9")[Certified exact bounds for adaptive quantitative group testing with two defectives], §5. Sections 6–10 also use the #link(fixed)[fixed-shore paper] and the #link(forest)[star-forest theorem].]
