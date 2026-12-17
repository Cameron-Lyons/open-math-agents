#import "style.typ": body, result, teal, muted, ink, rule
#let paper = "https://arxiv.org/pdf/2609.38489"
#let ask = paper+"#page=6"
#let original = "https://github.com/lefttosolve2/open-math-agents/pull/303898"
#let witness = "https://github.com/lefttosolve2/open-math-agents/blob/974c43ef0963f3578d6d52141ec150c36182a850/proofs/arxiv-2609.38489.lean"
#let source = "https://github.com/Cameron-Lyons/open-math-agents/tree/research/eleven-tests-2609-38489/certificates/ElevenTests"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:8pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Eleven tests identify two defectives among at most 329 items",number:"2609.38489",running:"Eleven tests",field:"Quantitative group testing",source:ask,written:source)
#set text(size:14pt)
#set par(leading:.75em,spacing:1em)
#show raw: set text(size:10.6pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)

= Eleven tests for two defectives

Exactly two distinct items in a population are defective. A test selects any subset of the items and returns its number of defectives. The subset may depend on all previous replies. How large a population can we search with certainty using eleven tests?

#result[
*Theorem 1.* The largest population is *329*. In particular, if $A(k)$ denotes the maximum for $k$ adaptive tests, then
$ A(11) = 329. $
The new upper bound is the impossibility of searching 330 items. The lower bound is due to #link(original)[damred], whose construction we check independently.
]

#link(ask)[Karpelevitch, §3.4], gave an eleven-test strategy for 328 items and asked about 329 and 330. The 329-item strategy starts by testing 192 items. Two pure replies reduce to one smaller population. The reply 1 gives a different problem, with one defective on each of two disjoint sides.

== A second exact value

Write $n(k,m)$ for the largest size of the other side when the given side has $m$ items. We also obtain
$ n(10,192)=137. $
Indeed, after the first reply 1 the construction searches $192 times 137$ in ten tests. Reply 2 shows that a single population of 192 is searchable in ten tests. If $192 times 138$ were searchable in ten, opening with 192 out of 330 would work for all three replies. This contradicts Theorem 1.

== How to read the proof

This is a finite computer-assisted proof. The lower check uses every hidden pair. The upper check follows the particular sequence of replies $1,1,1$ and then uses necessary conditions for all the replies to subsequent tests. We include the earlier rectangle exclusions on which the argument depends. All verification uses integer arithmetic.

#pagebreak()
= Checking the construction on 329 items

#link(witness)[The lower-bound file] supplied by damred gives one integer $T_i$ for each label $i$. The file #raw("strategy.txt") contains these 329 integers in the same order. A bit is indexed from 0, starting at the least significant position. Write $b(i,x)$ for bit $x$ of $T_i$.

== The public query

Give each label a register initially equal to 1. Test the labels whose current bit $b(i,x_i)$ equals 1. On reply $r$, replace
$ x_i quad "by" quad 2x_i+r-b(i,x_i) $
when the appended digit is 0 or 1. Otherwise discard that label. This uses only the public reply and the label's own data. Discarded labels cannot be defective.

For a genuine pair $i,j$, the appended digit for $i$ is exactly the bit of $j$, and conversely. Both registers therefore stay defined. Before test 11, their values are at most $2^11-1=2047$, as required. To trace a pair one can thus update its two registers without carrying the others.

#result[
*Lemma 2.* The 329 tables distinguish all $binom(329,2)=53,956$ unordered pairs in eleven tests.
]

*Proof.* For each pair, #raw("lower.py") starts with two registers equal to 1 and the empty word. For eleven rounds it reads the two bits, appends their sum to the word, and appends each bit to the other register. The resulting dictionary, keyed by complete reply words, has 53,956 entries with no collision.

At each prefix the program also records the membership required of every label occurring in a surviving pair. It checks agreement whenever the same label is encountered again at that prefix. This produces 40,605 queries, one for each reachable prefix of length less than eleven. All unused labels can be omitted. Replaying those subsets, without any registers, reproduces every word. The final word identifies the pair. $square$

For example, after three replies of 1, the surviving pairs form four disjoint rectangles of sizes $40 times 31$, $55 times 29$, $56 times 29$ and $76 times 13$. Their areas add to 5,447. The next query selects 177 items. The verification program can print their labels.

#pagebreak()
= What a test does to the possible pairs

View the possible pairs as edges of a graph with the items as vertices. A test partitions the edges according to whether zero, one or two endpoints belong to its subset. A rectangle $x times y$ is a complete bipartite graph. Lists of rectangles always have disjoint vertex sets, even when dimensions repeat.

#result[
*Lemma 3.* Suppose a test includes $i$ and $j$ vertices of the two sides of an $x times y$ rectangle. Its contributions to the three children are
#tbl((.8fr,2.7fr),
 [Reply],[Rectangles],
 [2],[$i times j$],
 [0],[$(x-i) times (y-j)$],
 [1],[$i times (y-j)$ and $(x-i) times j$],
)
For a list, concatenate the contributions for each reply. Omit empty rectangles.
]

*Proof.* Inspect the two membership bits. In the mixed child the two possible orders of those bits use disjoint parts of both sides. Different components remain disjoint. Conversely, given the counts in every component, one subset can implement all of them. $square$

The two children for 0 and 2 are called pure. Complementing the entire query exchanges the pure children and preserves the mixed list. We may choose one representative of each cut and its complement within a component, provided we consider both pure orientations independently for the other components. Fixing the first orientation removes only a global exchange.

== Three necessary conditions

With $k$ tests left, a list of total area greater than $3^k$ is impossible, by the number of reply words. Every component must be searchable on its own, by restriction. More generally we may delete any components, or any vertices, when seeking an obstruction. In particular, some checks drop isolated edges after testing the total area. All three conditions apply at every depth.

#pagebreak()
#set text(size:13.3pt)
#set par(leading:.66em,spacing:.89em)
= Restricting the first three tests

Let $w_k(b)$ be a proved upper bound on the larger side of a searchable rectangle whose smaller side has size $b$. A missing index beyond the end of a row means even the corresponding square is impossible. The file #raw("bounds.txt") specifies these bounds through nine tests. We prove the inputs separately below.

== The first test

Set $U_0=2$. Recursively take $U_(k+1)$ to be the maximum of $U_k$ and all $a+b$ with $1<=b<=a<=U_k$ and $a<=w_k(b)$. Indeed, at a division into two nonempty parts, both pure replies must admit a search in the respective part, and the mixed rectangle must be searchable. A part of size 1 is automatically allowed. An empty part cannot improve the previous upper bound. Hence $A(k)<=U_k$.

#block[
#set text(size:11.9pt)
#tbl((auto,)*12,
 [$k$],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],
 [$U_k$],[2],[2],[3],[5],[8],[13],[22],[38],[65],[112],[192],
)
]

For 330 items both first parts must therefore be at most 192. Up to exchange the larger size $x$ ranges from 165 through 192. Put $y=330-x$. The first reply 1 leaves $x times y$ with ten tests.

== The second and third tests

Choose $i$ of the $x$ items and $j$ of the $y$. Limit $2i<=x$ and, at equality, $2j<=y$ by complementation. Require every nonempty rectangle in Lemma 3 to pass the nine-test bound. There are 19,722 choices over all 28 openings. Both mixed components are nonempty in every one.

Apply Lemma 3 again, now to those two components. Each cut must pass the eight-test single-rectangle bounds and mixed area test. We also apply the additive inequalities below to the four mixed pieces together, and to each pair of pure pieces in at least one common orientation. We need only the unordered multiset on the mixed branch for what follows.

The following numbers count pairs of third cuts before merging equal lists. In each rectangle, #raw("divide") keeps $2i<=x$ and uses $2j<=y$ to break a tie. A pair is counted once if either relative pure orientation works.

#tbl((auto,auto,auto,auto,auto),
 [Opening],[$192+138$],[$191+139$],[$190+140$],[$189+141$],
 [Cut pairs],[3,288],[1,120],[285],[26],
)
The other 24 opening divisions all fail this check. The 4,719 cut pairs give *3,764 distinct lists*. Each list has four nontrivial rectangles. The function #raw("roots") verifies these counts using the inequalities proved next.

#pagebreak()
#set text(size:14pt)
#set par(leading:.75em,spacing:1em)
= Valid inequalities for lists

A price at budget $k$ consists of a nonnegative function $p$ on the rectangle shapes, with $p(emptyset)=0$, and a cap $P$. It is valid if every searchable list $L$ at this budget satisfies $sum_(R in L) p(R)<=P$, counting repetitions. Area with cap $3^k$ is one example.

== Three tests

Number the nonempty shapes by increasing larger side, breaking ties by increasing smaller side, using the bounds for three tests. There are 18. The 18 integers in a row of #raw("prices.txt") can be arbitrary between 0 and $10^8$. The cap is computed, never supplied.

Enumerate multisets of nonunit shapes in nondecreasing order to total area at most 27. At each prefix use the split of Lemma 3 recursively down to the volume test at zero tests, permitting deletion of isolated edges. Stop extending a failed prefix by restriction. Pad each surviving prefix with unit shapes to area 27 and maximize its total price over the resulting 5,616 lists. Any searchable list loses only unit shapes when reduced to a prefix in this enumeration. The padding restores at least as many as it lost, proving the cap by nonnegativity.

#result[
*Lemma 4.* Given prices $(p,P)$ and $(m,M)$ at $k-1$, let a cut of $R$ give pure rectangles $A,B$ and mixed rectangles $C,D$. Set
$ w(R) = min_"cuts" (p(A)+p(B)+m(C)+m(D)). $
Then $(w,2P+M)$ is a valid price at $k$, provided the minimum includes every possible first cut of a searchable component.
]

*Proof.* On any successful simultaneous cut, the total paid by the two pure children is at most $2P$, that of the mixed child at most $M$. The sum of the separate minima is no larger. $square$

We group 32 consecutive rows into a binary tree, pairing neighbors at each step with the first price used for pure and the second for mixed. Five pairings give a price at eight tests. There are 44 such trees. The method used to find the weights has no role in verification.

#pagebreak()
= Which cuts can be discarded?

A minimum in Lemma 4 can be taken over a larger set than the successful cuts. We always keep both pure orientations available. The mixed child is the same in the two orientations.

== Restrictions before propagation

Use every integer cut of the given shape, including cuts on the boundary. Discard it if any piece violates the single-rectangle bound at the child budget, or if the two mixed pieces together exceed the volume there. At levels four through six we may also apply the small recursion on those mixed pieces alone. At level eight apply the seven-test price bounds to the mixed pair.

These tests cannot remove a successful cut. Each child list of a successful simultaneous query is searchable. This is still true on deleting all but one component's contribution. The checks run in order of increasing budget and use only already justified lower-level bounds.

== Integer comparisons

Put $Q=10^6$. For a positive cap $P$ use the normalized charge
$ h(R) = floor(Q min(p(R),P) / P). $
For a zero cap the verifier checks that the corresponding values are zero and uses charge zero. Rounding down gives $sum h(R)<=Q$ on every searchable list. Repeated inequalities may be removed.

#tbl((1.2fr,1.1fr,2fr),
 [Tests],[Shapes],[Normalized inequalities],
 [4],[54],[292],
 [5],[169],[173],
 [6],[531],[100],
 [7],[1,669],[53],
 [8],[5,226],[45],
)

For example, the third-cut check sums the charges of all four mixed shapes for each of the 45 inequalities. Before considering pairs of cuts it may minimize each charge separately within each component. If the two minima already exceed $Q$, all pairs fail that inequality. Different minima may use different cuts. They still give lower bounds for every common choice.

#pagebreak()
= Pairing cuts at eight tests

Here the input is one of the 3,764 lists. Write $R_1,dots,R_4$ for its components. The fourth test has many choices. We show how to retain every possible successful choice using two smaller enumerations.

#result[
*Lemma 5.* Choose one eight-test price tree with seven-test prices $(p,P)$ and $(m,M)$ immediately below its root. Give each cut the cost vector
$ c_i=(p(A_i),p(B_i),m(C_i)+m(D_i)). $
For each $i$, let $l_i$ be the minimum coordinate sum of $c_i$ over the retained choices. Set $S=2P+M-sum_i l_i$. In a successful query, each coordinate of $sum_i c_i$ is between the corresponding entry of $(P,P,M)$ minus $S$ and that entry itself.
]

*Proof.* Every unused capacity is nonnegative by validity of the two child prices. Their sum is at most $S$, since each contribution costs at least $l_i$. This proves both bounds and excludes the list when $S<0$. $square$

== The two enumerations

Choose a tree whose normalized root charge for the list is largest. Check costs exactly in this tree. When forming either half, reject a pair exceeding any cap or exceeding the two minima plus $S$ in coordinate sum. Every full candidate extends a retained pair on each side of the division.

File each sum $c_3+c_4$ in a box using integer division on the three coordinates. The box width is an integer greater than $S$. For $c_1+c_2$ subtract its vector from $(P,P,M)$ to obtain the remaining capacities $x,y,t$. In the first coordinate look up every bin from $max(0,x-S)$ to $x$, and do the same for $y,t$. Each interval meets at most two bins. Compare the actual values inside the boxes against all three remaining capacities.

This enumerates a superset of the successful queries by Lemma 5. Apply all normalized seven-test prices to each child independently. The run reported here retained 5,190,511 choices, including repetitions, at this point.

#pagebreak()
= Checking the three children

A surviving fourth test gives two pure lists of up to four rectangles and one mixed list of up to eight, each with seven tests left. At least one of the three must be impossible for us to reject this test.

== Bounds on a partial choice

For each cut of each component, store the following orientation-independent charges. All have cap $Q$ on a successful simultaneous cut.

- For a normalized child price $h$, store $h(C)+h(D)$ for the mixed answer and $floor((h(A)+h(B))/2)$ for the two pure answers.
- For selected pairs of child prices, store the normalized value of $p(A)+p(B)+m(C)+m(D)$ with cap $2P+M$.

The first assertion is the child inequality, or the sum of two such inequalities divided by two. The second follows by the same summation as in Lemma 4, before taking a minimum.

For every charge, add up its individual minima across the as yet unassigned components. Reject a partial choice only if the assigned charges plus this lower bound exceed $Q$. The routine #raw("tryCuts") also sorts by one charge so that it can stop a loop once this inequality fails for the whole remaining suffix.

== What a successful cut requires

When a choice is complete, try all relative orientations of the pure pieces. Check both pure lists with the child prices. Above the stopping level, recurse on both pure lists in the same orientation and on the mixed list. The mixed list is independent of these orientations and needs only one check.

The fast pass splits at seven and six tests. The deeper pass also splits at five, using price bounds at four. Either pass can reject a child. On reaching a work limit, the current subproblem is treated as potentially searchable. Thus stopping early can only make a rejection harder. The caches require equality of the entire sorted list at a fixed depth in a fixed pass.

In the reported run the deeper pass was needed for 395 choices. No choice passed both checks. A rejection requires a failed necessary condition for every continuation that the search has to cover.


#pagebreak()
= Establishing the rectangle inputs

The proof needs only a short portion of the nine-test boundary. Here we derive every entry used as an upper bound. In particular the argument does not assume any result about eleven tests.

== Budgets zero through eight

Fix the defective on one side. Only one unknown remains on the other, so every reply has at most two possibilities. The larger side is therefore at most $2^k$. At zero tests only one edge is possible. For each subsequent budget $k<=8$, read the proposed row $w_k(1),dots,w_k(t)$ in #raw("bounds.txt"). Check the first entry by the binary bound, and exclude
$ (w_k(b)+1) times b quad (2<= b <= t), quad (t+1) times (t+1). $
Larger rectangles contain an excluded one. Test each exclusion by splitting with the already verified rows below it. These are the rows in #link(paper+"#page=15")[Karpelevitch, Table C.1]. The check in #raw("early8.cpp") rejects 130 rectangles with 4,758 distinct first cuts after filtering. It uses the recursion on the next page.

== The 24 exclusions at nine tests

#block[
#set text(size:12pt)
#tbl((auto,)*4,
 [Excluded],[Excluded],[Excluded],[Excluded],
 [$130 times 69$],[$119 times 76$],[$110 times 82$],[$103 times 88$],
 [$128 times 70$],[$117 times 77$],[$109 times 83$],[$102 times 89$],
 [$125 times 72$],[$116 times 78$],[$108 times 84$],[$101 times 90$],
 [$123 times 73$],[$114 times 79$],[$106 times 85$],[$100 times 91$],
 [$122 times 74$],[$113 times 80$],[$105 times 86$],[$99 times 92$],
 [$120 times 75$],[$112 times 81$],[$104 times 87$],[$95 times 95$],
)
]

Use 512 through smaller side 68. Each excluded $a times b$ gives the upper bound $a-1$ from index $b$ to just before the next index. In particular, use 127 at 71, and 98 at both 93 and 94. The square at 95 ends the row. These bounds need not be tight. This explains why the larger nine-test census can be omitted from the verification.

#pagebreak()
= The rectangle verifier

For clarity we describe the logic of #raw("earlier/census.cpp"). It is shared by the two computations of rectangle bounds. A list is represented by a multiset of shapes, since disjoint components can be relabeled independently. At each first cut of a single rectangle the verifier need only disprove the mixed child. The two pure components may be provisionally accepted after the individual bounds.

== Recursing through the budgets

At eight tests, form all cuts of the mixed list. Check all three child lists against prices and recurse on mixed only. At seven tests, check both pure children recursively, trying their relative orientations. Whenever these tests succeed, *save* the mixed child at six tests. There is no need to store more than one copy, even if several ancestors reach it. A trivial survivor at the top of this process prevents the claimed exclusion.

At the end, every saved list must fail the six-test check. This two-stage rule is sound because a solution passing the first stage would have to yield a solution of at least one saved list. The program enumerates the entire first stage even after an entry has been saved.

At six and five tests, check all three children recursively. At four, try cuts while keeping the current three-test lists as indices in the enumeration of 5,616 possibilities. Each appended rectangle updates the index of the multiset without isolated edges. A separate budget counts the remaining area. A missing index is impossible by restriction and the three-test check. At smaller budgets use the direct recursion from Lemma 3.

== Independent prices

The first pass uses 28 families of 16 three-test rows from #raw("first.txt"). For the final six-test check at the nine-test boundary it uses 18 families from #raw("second.txt"). Both passes recalculate every cap by the proof of Lemma 4. They may retain different subsets of inequalities. Through eight tests the first file alone suffices.

No upper bound is used to certify itself. In particular, constructing a table of indices does not restrict the initial shape being excluded. Only the child lookups are made in previously established rows.

#pagebreak()
= Two shortcuts in the rectangle checks

== Conditioning a lower bound

Choose one additive bound whose slack $S$ above the sum of its individual minima is small. For an option on component $i$, call the charge above its own minimum $e_i>=0$. Any successful choice has $sum e_i<=S$. Hence for an integer bin width $d>0$ it must have
$ sum_i floor(e_i/d) <= floor(S/d). $

For the remaining components, minimize each of the other charges separately under this relaxed constraint. Start with zero for the empty suffix, try every current option costing at most the available number of bins, and add the suffix minimum for the remaining bins. The result is a lower bound for every successful completion. After fixing several choices one may first subtract their exact excess from $S$. The verifier uses these lower bounds to skip branches.

== Handling stars

A star is a rectangle $a times 1$ of length $a$. Let $U_k(X,j)$ bound the total length of at most $j$ stars that may be added to list $X$ at budget $k$. Consider a cut of the nonstars giving children $A,B,H$, with $H$ mixed. Each star gives one pure piece on the side selected by its center, and one mixed piece. Either can be empty, and the two lengths sum to the original length.

Consequently any $j$ stars with combined length $s$ must satisfy
$ s <= max_(0<=t<=j) (U_(k-1)(A,t)+U_(k-1)(B,j-t)) + U_(k-1)(H,j). $
At three tests generate the bound by appending stars of lengths 0 through 8 successively using the transition table, always imposing the remaining volume. At four tests maximize the displayed right side over the cuts of $X$, again bounding by the remaining volume. If a child list itself fails, discard that cut.

At five tests the optional #raw("AppendBound") check applies the inequality to every prefix of the descending lengths, for two through eight stars and at most two other components. Deleting the other stars proves that every prefix must pass for the same cut of the nonstars. The code may choose $t$ independently for each prefix.

#pagebreak()
= Why the computation proves the upper bound

#result[
*Proposition 6.* No adaptive strategy on 330 items with two defectives succeeds in eleven tests.
]

*Proof.* Suppose such a strategy exists. The rectangle exclusions and first-test recurrence bound both opening parts by 192, so both are nonempty. Restrict to answer 1. The next test sizes pass all four individual bounds and hence occur in the second-cut loop. Its mixed child has two nonempty components. The strategy must solve this child in nine tests.

By Lemmas 3 and 4 the third test must give a retained pair of cuts, with both pure children passing in a common orientation. Its mixed list after $1,1,1$ must therefore be among the 3,764 examined. Each has four nontrivial components. In particular, none of the three replies on the chosen path has been assumed possible without checking that it has candidate pairs.

The successful fourth test is represented in the two enumerations by Lemma 5. Each of its three children must pass the necessary recursive checks. The finite computation rejects every such choice, a contradiction. $square$

For any population larger than 330, restrict a putative strategy to a fixed 330-item subset by intersecting every query with that subset. This leaves all replies of pairs inside the subset unchanged. Proposition 6 and Lemma 2 prove Theorem 1.

== Arithmetic and stored states

A price starts at most $10^8$ on any shape. The pieces partition the edges, so every propagated charge on area $a$ is at most $a dot 10^8$. A cap at level $k$ is at most $3^k dot 10^8$. Scaling by $10^6$ through eight tests is within signed 64-bit range. Normalized sums in the recursion involve at most 128 components, each contributing at most $2 dot 10^6$ per coordinate.

Entries in the earlier compact cache store their entire reduced keys. The radices for four, five and six tests are 60, 180 and 540, with at most 10, 8 and 6 digits respectively. Each encoded list fits below $2^61$, leaving room for level and result. Other tables compare the full keys. Eviction only causes recomputation.


#pagebreak()
= Reproducing the proof

The #link(source)[certificate directory] includes all source code, the strategy data and the price rows. Use Python 3.9 or later and a #box[C++17] compiler. The programs run offline. From that directory run

#block(fill:rgb("#f2f6f8"),width:100%,inset:9pt)[
#raw("python3 -B check.py --full --jobs 4")
]

The full command verifies the rectangle bounds, replays the lower witness and rebuilds the upper check from its source. Omit #raw("--jobs 4") for lower memory use. The option #box[#raw("--earlier")] selects the rectangle checks alone. Without either mode flag the program takes the rectangle bounds as given and checks the rest of the proof.

== Checks that can be read separately

- #raw("lower.py") reads the table and reconstructs an adaptive decision tree. For example #raw("python3 -B lower.py --hidden 2 129") produces #raw("21211221111"). The option #raw("--answers 111") gives the next query after three mixed replies.
- #raw("upper.cpp") takes #raw("bounds.txt") and #raw("prices.txt"). It builds the base lists and propagates prices, forms the 3,764 lists and excludes them. It stops with an error if a list remains undecided.
- #raw("earlier/early8.cpp") and #raw("earlier/census.cpp") use the same rectangle indices through eight tests. The Python driver checks agreement with the first nine rows in #raw("bounds.txt"). Its last row is verified at the beginning of every constant run and at the extra square.

== Source and credit

F. Karpelevitch, #link(paper)[_Certified exact bounds for adaptive quantitative group testing with two defectives_], §3.4 and Table C.1, supplies the question, the earlier rectangle table and the original lower bound of 328.

The 329-item construction is #link(original)[damred's contribution]. The exact #link(witness+"#L226-L884")[source integers] are from commit #raw("974c43ef0963"). The file #raw("NOTICE") records the extraction and attribution. The earlier submission gives a Lean proof of the lower bound. The new upper bound here uses the written argument and the supplied finite checks.

