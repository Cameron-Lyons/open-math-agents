#import "style.typ": body, result, teal, muted, ink, rule
#let paper = "https://arxiv.org/pdf/2609.38489"
#let sec = paper+"#page=5"
#let method = "https://github.com/Cameron-Lyons/open-math-agents/tree/c21c9fab9729c519dda9653684ed76c026e72a57/certificates/ElevenTests"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:8pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Ten tests for two equal populations",number:"2609.38489",running:"The square threshold",field:"Quantitative group testing",source:sec,written:method)
#set text(size:14pt)
#set par(leading:.75em,spacing:1em)
#show raw: set text(size:10.6pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)

= Ten tests for two equal populations

There are two disjoint sets of $n$ items. Each contains one defective. A test chooses any subset of their union and reports how many defectives it contains. The next test may depend on all earlier replies. What is the largest $n$ for which ten tests suffice to identify both items in every case?

#result[
*Theorem 1.* The maximum is *162*. In graph notation,
$ M(K_(162,162)) = 10, quad M(K_(163,163)) > 10. $
The construction distinguishes all *26,244* pairs. Its first test selects 70 items on one side and 64 on the other.
]

Nine tests have only $3^9=19,683$ possible reply words, so the upper bound of ten tests on the first graph is sharp. A strategy on any larger square would restrict to a strategy on the square of side 163. Conversely the construction works on every smaller square by ignoring extra labels.

The first three tests along consecutive replies of 1 split the remaining pairs as follows. The full strategy prescribes a different continuation for every reply history that still needs a test.

#tbl((auto,)*4,
 [Earlier replies],[Reply 0],[Reply 1],[Reply 2],
 [None],[9,016],[12,748],[4,480],
 [1],[3,520],[5,408],[3,820],
 [11],[1,665],[2,028],[1,715],
)

== Context

#link(sec)[Karpelevitch, §3.3], gives partial results on two populations with nine tests, including the square threshold of 94. We determine the next square threshold. This is an extension of the finite tables. Unequal side lengths may have a larger product. For instance, #link("https://github.com/lefttosolve2/open-math-agents/pull/303898")[damred's construction] includes a ten-test search on $192 times 137$.

== Method

The proof is computer-assisted. We give a compact decision tree and check it by following each possible pair. To rule out the next square we use two successive replies of 1, then combine integer inequalities and enumeration on the four remaining rectangles. The proof below includes the earlier bounds used by the calculation.

#pagebreak()
= Reconstructing all 26,244 searches

Start with the full set of possible pairs. For a fixed reply history, group the left labels according to their identical nonempty sets of possible partners. The verifier checks that distinct partner sets are disjoint. This gives rectangles with private labels. Put the larger side first, retaining the left side first on a tie. Order equivalent blocks by their labels.

== How to read an instruction

In #raw("square162.txt") a line starts with the remaining budget $k$ followed by one or more groups $x,y,i,j$. The key is $k$ and the sorted list of dimensions $(x,y)$ of all nonempty rectangles of area greater than one. In each such rectangle select the first $i$ and first $j$ labels on the two sides, in increasing order.

For example, after the first mixed reply the blocks have dimensions $92 times 64$ and $98 times 70$. Their cuts are $(64,48)$ and $(34,22)$. Another mixed reply leaves $48 times 28$, $48 times 34$, $64 times 16$ and $64 times 22$. The next cuts in that order are $(36,22)$, $(23,17)$, $(4,0)$ and $(38,14)$.

Each isolated pair has two private labels. Assign it the smallest reply whose current group has fewer than $3^(k-1)$ pairs, by selecting that many of its labels. The verifier counts these groups using the candidate pairs themselves.

#result[
*Lemma 2.* These instructions distinguish all hidden pairs within ten tests.
]

*Proof.* The program #raw("labels.py") partitions each remaining set of pairs by the actual number of selected endpoints. It tests the budget, the availability of each instruction and the uniqueness of the pair at every leaf. A second loop follows each initial pair through the resulting query map and checks its leaf. All 843 instructions are used, at 16,129 distinct histories.

#tbl((auto,)*6,
 [Tests used],[6],[7],[8],[9],[10],
 [Leaves],[9],[16],[33],[875],[25,311],
)

These leaves account for all pairs. Each query was constructed from the previous replies alone. $square$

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
= Following two replies of one

Let $w_k(b)$ be an upper bound on the larger side of a searchable rectangle whose smaller side has size $b$. Beyond the end of a row even the corresponding square is impossible. The file #raw("bounds.txt") supplies the bounds proved on pages 9–11.

== First test on the square of side 163

Take $i$ items from the first side and $j$ from the second. It suffices to consider $0<=i<=81$ and $0<=j<=163$ by global complementation. By Lemma 3 each of the following four rectangles must be searchable in nine tests.

$ (i,j), quad (163-i,163-j), quad (i,163-j), quad (163-i,j). $

Only *798* cuts pass all four bounds. All four pieces are then nonempty. Keep the mixed reply. It leaves the last two rectangles.

== Second test

Consider all cuts of each of these two rectangles, up to separate complementation. As before, keep one representative by comparing the first coordinate of the cut to half the first side and using the second coordinate to break a tie. Use the single-rectangle bounds at eight tests and the volume test on each mixed contribution.

The four mixed components together must satisfy all 45 eight-test inequalities derived on the next two pages. The two pure lists must both satisfy these inequalities in at least one common relative orientation. The procedure #raw("square") counts a pair of cuts once if either orientation works.

#result[
This gives *3,466* cut pairs, with *1,735* distinct unordered lists of four rectangles after the replies $1,1$. Each component is nonempty and has more than one pair.
]

The possible future tests depend only on this multiset of shapes. Disjoint labels can be renamed independently, so each list needs to be ruled out just once.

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

For example, to check the two pure replies to the second test, pair the two first pure pieces together and the two second pieces together. Sum each price over each pair, rejecting that orientation if a sum exceeds $Q$. Repeat with the pieces of the second component exchanged. Both orientations give the same four mixed pieces.

#pagebreak()
= Pairing cuts at eight tests

Here the input is one of the 1,735 lists. Write $R_1,dots,R_4$ for its components. The third test has many choices. We show how to retain every possible successful choice using two smaller enumerations.

#result[
*Lemma 5.* Choose one eight-test price tree with seven-test prices $(p,P)$ and $(m,M)$ immediately below its root. Give each cut the cost vector
$ c_i=(p(A_i),p(B_i),m(C_i)+m(D_i)). $
For each $i$, let $l_i$ be the minimum coordinate sum of $c_i$ over the retained choices. Set $S=2P+M-sum_i l_i$. In a successful query, each coordinate of $sum_i c_i$ is between the corresponding entry of $(P,P,M)$ minus $S$ and that entry itself.
]

*Proof.* Every unused capacity is nonnegative by validity of the two child prices. Their sum is at most $S$, since each contribution costs at least $l_i$. This proves both bounds and excludes the list when $S<0$. $square$

== The two enumerations

Choose a tree whose normalized root charge for the list is largest. Check costs exactly in this tree. When forming either half, reject a pair exceeding any cap or exceeding the two minima plus $S$ in coordinate sum. Every full candidate extends a retained pair on each side of the division.

File each sum $c_3+c_4$ in a box using integer division on the three coordinates. The box width is an integer greater than $S$. For $c_1+c_2$ subtract its vector from $(P,P,M)$ to obtain the remaining capacities $x,y,t$. In the first coordinate look up every bin from $max(0,x-S)$ to $x$, and do the same for $y,t$. Each interval meets at most two bins. Compare the actual values inside the boxes against all three remaining capacities.

This enumerates a superset of the successful queries by Lemma 5. Apply all normalized seven-test prices to each child independently. The run reported here retained 3,099,393 choices, including repetitions, at this point.

#pagebreak()
= Checking the three children

A surviving third test gives two pure lists of up to four rectangles and one mixed list of up to eight, each with seven tests left. At least one of the three must be impossible for us to reject this test.

== Bounds on a partial choice

For each cut of each component, store the following orientation-independent charges. All have cap $Q$ on a successful simultaneous cut.

- For a normalized child price $h$, store $h(C)+h(D)$ for the mixed answer and $floor((h(A)+h(B))/2)$ for the two pure answers.
- For selected pairs of child prices, store the normalized value of $p(A)+p(B)+m(C)+m(D)$ with cap $2P+M$.

The first assertion is the child inequality, or the sum of two such inequalities divided by two. The second follows by the same summation as in Lemma 4, before taking a minimum.

For every charge, add up its individual minima across the as yet unassigned components. Reject a partial choice only if the assigned charges plus this lower bound exceed $Q$. The routine #raw("tryCuts") also sorts by one charge so that it can stop a loop once this inequality fails for the whole remaining suffix.

== What a successful cut requires

When a choice is complete, try all relative orientations of the pure pieces. Check both pure lists with the child prices. Above the stopping level, recurse on both pure lists in the same orientation and on the mixed list. The mixed list is independent of these orientations and needs only one check.

The fast pass splits at seven and six tests. The deeper pass also splits at five, using price bounds at four. Either pass can reject a child. On reaching a work limit, the current subproblem is treated as potentially searchable. Thus stopping early can only make a rejection harder. The caches require equality of the entire sorted list at a fixed depth in a fixed pass.

In the reported run the deeper pass was needed for 2,354 choices. No choice passed both checks. A rejection requires a failed necessary condition for every continuation that the search has to cover.


#pagebreak()
= Establishing the rectangle inputs

Only eleven exclusions from the nine-test boundary are needed. We give a way of deriving all the input bounds without assuming that table.

== Budgets zero through eight

Fix the defective on one side. Only one unknown remains on the other, so every reply has at most two possibilities. The larger side is therefore at most $2^k$. At zero tests only one edge is possible. For each subsequent budget $k<=8$, read the proposed row $w_k(1),dots,w_k(t)$ in #raw("bounds.txt"). Check the first entry by the binary bound, and exclude
$ (w_k(b)+1) times b quad (2<= b <= t), quad (t+1) times (t+1). $
Larger rectangles contain an excluded one. Test each exclusion by splitting with the already verified rows below it. These are the rows in #link(paper+"#page=15")[Karpelevitch, Table C.1]. The check in #raw("early8.cpp") rejects 130 rectangles with 4,758 distinct first cuts after filtering. It uses the recursion on the next page.

== The eleven exclusions at nine tests

#tbl((auto,)*4,
 [Excluded],[Excluded],[Excluded],[Excluded],
 [$112 times 81$],[$103 times 88$],[$100 times 91$],[$96 times 94$],
 [$108 times 84$],[$102 times 89$],[$99 times 92$],[$95 times 95$],
 [$104 times 87$],[$101 times 90$],[$97 times 93$],[],
)

Use 512 through smaller side 80. The exclusion of $112 times 81$ gives the bound 111 at 81 through 83. Similarly use 107 at 84 through 86. From 87 to 94 use one less than the displayed larger dimension. Finally $95 times 95$ ends the row. These bounds follow by restriction and suffice even where the actual widths are smaller.

The location of these exclusions matters. For instance, $98 times 92$ is a feasible child of the search at side 162. The obstruction $97 times 93$ eliminates every proposed child having at least 97 on one side and 93 on the other. The obstruction $112 times 81$ has a different role. It also rules out $112 times 82$ and $112 times 83$, which is why only one check is needed for this run of equal upper bounds.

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
= Proof of the upper bound

#result[
*Proposition 6.* A strategy on $163 times 163$ cannot succeed in ten tests.
]

*Proof.* Suppose a strategy succeeds. All four rectangles arising from its first test must obey the individual nine-test bounds, since any child may be restricted to a single component. Thus the test occurs in the first enumeration on page 4. Its mixed reply is possible.

For the next test, each successful pure child must satisfy all its price inequalities in the orientation used by the strategy. The mixed child must satisfy its inequalities as well. By Lemmas 3 and 4 this leaves one of the 1,735 lists checked by #raw("upper.cpp"). This mixed reply too is possible.

By Lemma 5, the third test occurs in the enumeration on page 7. Since the strategy succeeds, all three children pass the recursive necessary conditions. The finite computation rejects all 3,099,393 choices that passed the preliminary inequalities. This is a contradiction. $square$

Together with Lemma 2, the nine-test counting obstruction and restriction to smaller squares, this proves Theorem 1.

== Arithmetic and stored states

A price starts at most $10^8$ on any shape. The pieces partition the edges, so every propagated charge on area $a$ is at most $a dot 10^8$. A cap at level $k$ is at most $3^k dot 10^8$. Scaling by $10^6$ through eight tests is within signed 64-bit range. Normalized sums in the recursion involve at most 128 components, each contributing at most $2 dot 10^6$ per coordinate.

Entries in the earlier compact cache store their entire reduced keys. The radices for four, five and six tests are 60, 180 and 540, with at most 10, 8 and 6 digits respectively. Each encoded list fits below $2^61$, leaving room for level and result. Other tables compare the full keys. Eviction only causes recomputation.


#pagebreak()
= Reproducing the calculation

The package contains the source, every cut of the constructed strategy, and the price data used for the exclusions. The complete run needs Python 3.9 or later and a C++17 compiler. From the certificate directory run

#block(fill:rgb("#f2f6f8"),width:100%,inset:9pt)[
#raw("python3 -B check.py --full --jobs 3")
]

Use #raw("--earlier") in place of #raw("--full") to check just the rectangle premises. Omitting both flags runs the square calculation with the supplied premises. For lower memory use omit #raw("--jobs 3"). All checks run offline.

== Separate checks

- #raw("labels.py") reads the 843 instructions. For example, #raw("python3 -B labels.py --hidden 10 25") prints the tests for labels 10 and 25, with answer word #raw("2201212111"). Use #raw("--answers 11") to obtain the next query after two replies of 1.
- #raw("upper.cpp") takes #raw("bounds.txt") and #raw("prices.txt"). It computes the 5,616 base lists, propagates prices, generates the four-rectangle lists and rejects them. Any undecided list stops the verification.
- #raw("earlier/early8.cpp") and #raw("earlier/census.cpp") verify the rectangle upper bounds. The Python driver checks the table against the C++ inputs and converts its ninth row into the eleven adjacent exclusions.

== Sources

F. Karpelevitch, #link(paper)[_Certified exact bounds for adaptive quantitative group testing with two defectives_], §§3.2–3.4 and Table C.1, gives the finite problems and earlier tables. His square result for nine tests concerns 94 items on each side.

The method of checking component lists by prices also appears in our #link(method)[proof of the eleven-test maximum]. This package includes the routines it uses. Both proofs use the same three-test starting prices. The ten-test construction includes a nine-test strategy for $98 times 92$ on one pure branch. The verifier replays that branch from the supplied instructions.

