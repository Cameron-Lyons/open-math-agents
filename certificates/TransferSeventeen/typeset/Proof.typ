#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let frontier = gh+"3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier"
#let prev = gh+"60367160fcedcc0232826c9a3557c91b75c71192/certificates/AdaptiveSearch"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:8pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#let prior = gh+"cc591533bf9dc610b965eb6c21cf14eec9768c39/certificates/TenRows"
#let qrt = gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers"
#show: body.with(title:"Antidiagonal transfer through seventeen rows",number:"2609.38489",running:"Moving one item",field:"Quantitative group testing",source:paper+"#page=9",written:prior)
#set text(size:14.1pt)
#set par(leading:.72em,spacing:.97em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)
#let br=pagebreak

= Moving one item between two sets

Each of two disjoint sets contains one hidden item. A test selects a subset of their union and reports how many of the two hidden items it contains. Later tests may use the earlier replies. A rectangle of $m$ rows and $n$ columns is *searchable* in $k$ tests if the hidden pair can always be identified within this budget.

#result[
*Theorem.* Let $k>=0$ and $n>=m>=2$ be integers. If $m<=17$ and the rectangle with $m$ rows and $n$ columns is searchable in $k$ tests, so is the rectangle with $m-1$ rows and $n+1$ columns.
]

This proves #link(paper+"#page=9")[Karpelevitch's Conjecture 5.1] through seventeen rows. The new cases at unrestricted budgets are sixteen and seventeen. We include the checks for #link(prior)[the earlier range through fifteen]. A #link(qrt)[separate result] extends to twenty-one rows when $k>=100$. We leave the unrestricted conjecture open.

== What must be compared

Let $n(k,m)$ be the maximum searchable width, or zero if no positive width works. Fixing the hidden row leaves a binary search, so $n(k,m)<=2^k$. Put $D_m(k)=2^k-n(k,m)$. We need a *necessary* deficit $a$ on $m$ rows and an *attainable* deficit $b$ on $m-1$ rows with $a>b$. Indeed
$ n+1 <= 2^k-a+1 <= 2^k-b. $
Delete surplus columns from the second strategy. The two estimates can come from different arguments. Neither needs to be sharp.

#tbl((auto,)*4, [Tests],[Upper bound at 17],[Reached at 16],[Gain at least],
[10],[777],[778],[1], [11],[1,699],[1,700],[1], [12],[3,615],[3,617],[2])

The argument uses explicit integer certificates for the finite comparisons and polynomial induction for every budget from 48 onward.

#br()
= 1. What a test does

A state is a disjoint union of complete rectangles. A rectangle of height $r$ and width $w$ represents all possible pairs of its row labels and column labels. Different rectangles have disjoint label sets on both shores. Any subfamily is searchable if the full state is searchable. We may also delete individual rows and columns.

With $t$ tests left write $d=2^t-w$ for a block's deficit. Select $u$ rows, leave $v=r-u$, and partition the columns into selected and remaining pieces. For $Q=2^(t-1)$ write their widths as $Q-x$ and $Q-y$. Then
$ x+y=d, quad 0 <= x,y <= Q. $
Indeed, after fixing any row, each column piece is a binary search with $t-1$ tests. This also holds for an empty column piece. The following table lists the child blocks as *(height, deficit)*.

#tbl((auto,)*3,
 [Reply 2],[Reply 0],[Reply 1],
 [$(u,x)$],[$(v,y)$],[$(u,y), (v,x)$])

Omit height zero throughout. Keep zero widths if convenient. Disjointness holds in every child. Applying the table to each parent block and concatenating the results is an exact recursion. Tests for different blocks can be combined because the labels are disjoint.

== When every block has one row

Put $L_j (t)=sum_(i>=0) (j-2^i)_+ binom(t,i)$, where $z_+=max(z,0)$. Here $L_0=L_1=0$. For each subset of $j$ stars the sum of its deficits must be at least $L_j (t)$. It suffices to test the $j$ smallest deficits for each $j$.

For the converse we use the theorem for at most sixteen stars in #link(star+"#page=22")[arXiv:2609.38284v2, Appendix A.2]. Our explicit strategies use at most sixteen. Empty components can be kept in these tests since $L_(j+1)(t)-L_j (t)<=2^t$. The necessary inequalities apply also to subfamilies of stars in larger states.

== Input values

For up to eight tests use #link(paper)[Appendix C.1 of the source paper]. For nine use the #link(frontier)[nine-test frontier]. Each line of #raw("bounds.txt") gives the budget, the number of entries, then the widths in increasing row order through the largest square. Beyond the list, count entries at least the requested height by transposition. For up to eight rows use #link(fixed+"#page=10")[arXiv:2611.09076v2, Supplement S1].

#br()
= 2. Lower bounds from row counts

Let $h$ now be a list of positive heights and let $S$ denote its total deficit. Write $R_t (h)$ for the following lower bound. The empty list costs zero. At $t=0$ the cost is the length of $h$ minus one if any height equals one, and the length otherwise. At most one hidden pair can remain.

For a row choice form three lists. The mixed list $M$ contains every positive part of every row split. The lists $A$ and $B$ contain the pure-answer blocks from *unsplit* parents only, in replies 2 and 0 respectively. Set
$ R_t (h)=min ( R_(t-1)(M)+R_(t-1)(A)+R_(t-1)(B) ), $
with the minimum over row choices. Each column piece is counted exactly once. This proves $S>=R_t (h)$ by induction.

== Allowing two units of weight

For positive weights $w_i in {1,2}$ on the blocks let $W_t (h,w)$ bound $sum_i w_i d_i$ from below. On single rectangles use input widths through nine tests or at most eight rows. At zero tests subtract the largest weight on a singleton row from $sum_i w_i$, subtracting zero if there is no singleton. For stars use $L_s (t)+L_b (t)$ with $s$ stars, $b$ of weight two.

For a fixed row choice give each column piece of block $i$ exactly $w_i$ units. Distribute the units in all integer ways over its appearances in the three children. Delete zero weights. Each distribution gives a valid bound by summing the three child bounds. Take the maximum over distributions and the minimum over row choices.

For uniform weights two, round the bound up to an even integer and divide by two to obtain the unit bound $U_t (h)$. For a mixture also take the maximum with $U_t (h)+U_t (h_2)$, where $h_2$ retains just the doubled blocks. All updates are valid by integrality and restriction. The verifier handles each list at all budgets, in order of increasing total height, then decreasing length, then uniform weights before mixtures. If any block splits, each child with unchanged total height has more blocks. Otherwise a child can repeat the parent list at one fewer test. In this last case the mixed answer repeats the list and the pure answers divide it. This justifies the order.

#br()
= 3. A distinguished block

Some exclusions use an inequality conditional on equality in the unweighted bound. Consider one block of height $r$ beside a list $h$. Put $R=R_t (h+r)$, where $+$ on lists denotes concatenation. If $S=R$, we will lower-bound the distinguished deficit $d$ by $C_t (r,h)$. Use $R_t ((r,))$ when $h$ is empty, $t=0$ or $r=1$.

Otherwise choose rows in $h$, forming $M,A,B$ as before, and split $r=u+v$. Write $q=t-1$. Insert the positive parts into $M$ and insert $r$ into the appropriate pure list if unsplit. Keep the choice only if the three resulting $R_q$ costs sum to $R$.

#result[
Every group in a retained choice must attain its own $R_q$ cost. All three bounds sum to $R$, the assumed total, and each piece occurs once in this sum.
]

If $v=0$, use $C_q (r,M)+C_q (r,A)$. If $u=0$, replace $A$ by $B$. If both parts are positive, the pieces $x$ and $y$ of §1 satisfy
$ x &>= max(C_q (v,M+u), R_q (A+u)-R_q (A)), \
  y &>= max(C_q (u,M+v), R_q (B+v)-R_q (B)). $
For example, the selected piece occurs on $v$ rows in the mixed group. It also occurs on $u$ rows beside $A$ in reply 2, and $A$ itself costs exactly $R_q (A)$. This proves both bounds on $x$. Use the larger of the sum of the two displayed bounds and $R_q ((u,v))$. Minimize over retained choices to define $C=C_t (r,h)$.

Let $P$ be the §2 bound on $S+d$. With $N=max(1,1+R+C-P)$ we have
$ N S+d >= N R + C. $
When $S=R$ this was just proved. Otherwise $S>=R+1$ and $N S+d >= (N-1)(R+1)+P$. This last expression is at least $N R+C$ by the definition of $N$.

#br()
= 4. An inequality at seven tests

Some short budgets need a constraint that sees both side lengths. Assign an integer price to each rectangle. If every searchable disjoint list has price sum at most a specified cap, we can bound linear combinations of its deficits. We construct one such price system at seven tests from the sixteen rows of #raw("prices.txt").

== Three tests

Index an empty rectangle by zero. List each nonempty searchable rectangle with its larger side first, in lexicographic order, using #raw("bounds.txt"). Its first index is one for a single edge. The price of an empty rectangle is zero. Each file row lists the nonnegative prices for indices starting at one.

Enumerate multisets of rectangles other than isolated edges, with total area at most 27. For one such list discard it only if the following recursive necessary test fails. At budget $t$, require area at most $3^t$ since every possible pair needs a distinct reply string. Delete isolated edges. Accept the empty or one-block list if it passes the single-rectangle table. Otherwise try every joint test, requiring all three resulting lists to pass the same check at budget $t-1$. At zero tests the area condition suffices.

Every prefix of a searchable list is searchable, so the recursion may check partial children as blocks are appended. For each block try its row and column counts up to simultaneous complement. Try both assignments of the resulting pure children to replies 0 and 2. Complement leaves the mixed list unchanged. If the current pure lists coincide the two assignments agree up to exchange. These symmetries preserve all possibilities.

#result[
Pad each surviving list back to area 27 with isolated edges. Every searchable list is a sublist of one of the 5,616 resulting lists. Padding is used only for an upper bound on a nonnegative sum. Take the largest price sum among these lists for each of the sixteen rows.
]

#br()
= 4.1. Raising the budget

From two price rows $p,q$ at $t-1$ with caps $P,Q$, build one price row at $t$. For a rectangle $R$ at $t$, minimize
$ p(R_0)+p(R_2)+q(S)+q(T) $
over its row and column choices. Here $R_0,R_2$ are its pure children and $S,T$ the two mixed blocks. Omit choices failing the individual width bounds at $t-1$ or having mixed area above $3^(t-1)$.

If a list is searchable, each block's actual choice is among the candidates. Summing its price minima is bounded by the prices of the actual children, hence by $2P+Q$. This argument uses the same input row for both pure answers. Complement symmetry can therefore be used separately on each block.

Pair adjacent rows in order, first for pure replies and second for mixed. At seven tests one row $p$ remains, with cap
$ C = 2" "263" "323" "494. $
Set $U=10^6$ and $c(r,j)=floor(U p(r,j)/C)$. The sum of $c$ over any searchable seven-test list is at most $U$.

== From prices to deficits

For a nonnegative integer weight $w$ define
$ I(r,w)=min_(0<=j<=n(7,r)) (200w (128-j)+c(r,j)). $
The candidate $j=0$ accounts for zero width. For a searchable list with heights $r_i$ and deficits $d_i$, use its actual width in each minimum and add. Since the sum of the prices is at most $U$, this gives
#result[
$ sum_i w_i d_i >= ceil((sum_i I(r_i,w_i)-U)/200). $
]
The factors 200 and $10^6$ are merely integer scales. All prices, minima and rounding operations are recomputed by #raw("resource7.py"). The final proof uses this inequality only when excluding widths at sixteen rows with ten tests and at seventeen rows with ten through twelve tests.

#br()
= 5. An exclusion certificate

Fix a positive integer $D$. To prove $D_m(k)>=D$, observe that a solution wider than $2^k-D$ would, by deleting columns, give a strategy at deficit $D-1$. We rule it out by enumerating row counts. Complementing a query exchanges 2 and 0 and preserves 1, so only the lexicographically earlier of each complementary pair is needed.

At any test, charge every column piece once. One choice uses the full mixed answer and the two unsplit pure subfamilies. Another uses both full pure answers and the pieces of the mixed answer absent from them. Sum the three $U$ bounds for each choice. If continuing into the mixed answer, keep the two unsplit pure costs from the first choice as already paid. Their sum over successive mixed edges is disjoint from the current pieces. Dropping those costs on a pure edge is safe since any single child uses each column piece at most once.

== Positive integer combinations

If these simple bounds do not suffice, the record can request another test at any child already exposed. Every putative strategy must specify a continuation at that child. Alternatively the record gives an integer combination of inequalities from §§2–4.1 on children of the tests so far. Subfamilies may be used. Add all the inequalities, aligning identical piece variables.

Starting at the last test, replace the terms $a x + b y$ for each parent component by $max(a,b) d$, using $x,y>=0$ and $x+y=d$. Accumulate the new coefficients at the earlier test that produced that component. Repetition ends with $c d_"root" >= L$. A leaf is accepted only if $L>c(D-1)$.

#result[
*Coverage.* Every choice at an expanded test is either eliminated immediately, eliminated by a sum, or followed by a complete enumeration at a new child. This proves exclusion by induction up the finite record. All column counts are covered by the inequalities. To exclude a particular first split even at equality, start with that split alone and replace $D-1$ throughout by $D$.
]


#br()
= 6. Finite strategies

For each budget through nine tests, read all $m>=2$ for which $n(k,m)>=m$ and compare the maximum width directly with the entry at $m-1$. Counting all eligible widths, this checks 22,950 pairs over these budgets, including every height beyond seventeen that can occur there.

== Ten through forty-seven tests

For the attainable deficit $b$ use the exact inputs for up to eight rows, followed by the records in #raw("plans/") and the constructions of §8 from their respective starts. The finite plans store a stream of row choices and a stream of deficits beginning with the root deficit. Read one row count and two piece deficits per block. Form the three replies by §1 and visit them in order 2, 1, 0. Within reply 1 place the selected rows of each parent before its other rows.

Each plan specifies a maximum height for terminal rectangles. The nine-row file uses the implicit limit eight and a string of single digits for the row counts. A single rectangle at or below the limit uses an input value or a construction already checked at a smaller height. At a star forest the verifier checks the subset conditions, including the case of an empty state. It also checks the widths at every node and exhausts both streams.

== An example with sixteen rows

At $k=11$ begin with 1,700 columns. The record in #raw("bridge-16.json") selects six rows and 820 columns, leaving ten rows and 880 columns. The column deficits are 204 and 144. The next possibilities, shown with widths, are

#tbl((auto,)*3,
 [Reply 2],[Reply 0],[Reply 1],
 [$6 times 820$],[$10 times 880$],[$6 times 880 quad + quad 10 times 820$])

The mixed answer is one search on two disjoint blocks. The record supplies 95 tests in the tree above its terminal problems. Only one path is taken. Section 7.1 rules out a width of 1,700 at seventeen rows.

#br()
= 7. Finite comparisons

Start with $a=U_k((m,))$ at heights above eight and use the exact inputs at smaller heights. For the indicated shortfalls we improve $a$ by §5. Each table shows the initial bound $U$, the proved bound $a$, an attainable deficit $b$ one row lower, and the number of integer combinations in the stronger proof.

== Sixteen rows to fifteen

#tbl((auto,)*6,[$k$],[$U$],[$a$],[$b$],[$a-b$],[Combinations],
[10],[221],[231],[225],[6],[2392],
[11],[310],[322],[321],[1],[2627],
[12],[432],[443],[442],[1],[80],
[15],[1022],[1052],[1022],[30],[1642],
[16],[1306],[1314],[1313],[1],[14],
[17],[1647],[1687],[1649],[38],[182],
[18],[2052],[2078],[2077],[1],[46],
[19],[2511],[2572],[2571],[1],[105],
[20],[3027],[3110],[3104],[6],[14],
[21],[3643],[3731],[3730],[1],[12],
[22],[4394],[4503],[4502],[1],[74],
[23],[5278],[5383],[5382],[1],[96],
[24],[6251],[6302],[6301],[1],[49],
[25],[7299],[7306],[7305],[1],[10])

The fourteen records expand 123 tests. The two simple sums of §5 close 13,022 choices. Integer combinations close a further 7,343. At the remaining 24 budgets in this interval the initial bound already exceeds the required construction cost.

For example, at 11 tests the deficit of 322 leaves room for at most 1,726 columns on sixteen rows. The fifteen-row strategy selects five rows and 832 of its 1,727 columns. The piece deficits are 192 and 129.

#br()
= 7.1. Seventeen rows to sixteen

#tbl((auto,)*6,[$k$],[$U$],[$a$],[$b$],[$a-b$],[Combinations],
[10],[233],[247],[246],[1],[3396],
[11],[334],[349],[348],[1],[28616],
[12],[469],[481],[479],[2],[16758],
[13],[643],[653],[652],[1],[758],
[14],[860],[870],[869],[1],[142],
[15],[1132],[1140],[1139],[1],[106])

These six files expand 167 tests. The simple sums close 5,951 choices and the combinations close 49,776. At eleven tests alone, 5,604 summands use §4.1. This is where the seven-test constraint is used most often.

From 16 through 47 tests the initial bound suffices. The closest comparison is at 22 tests, where $a=5087$ and $b=5086$. At 47 tests these values are 112,461 and 82,608. The transcript gives each comparison.

== Smaller heights

Three additional records improve the initial bound at fourteen and fifteen rows. Their data are

#tbl((auto,)*6,[$m$],[$k$],[$U$],[$a$],[$b$],[Combinations],
 [14],[10],[187],[190],[189],[12],
 [15],[10],[202],[211],[210],[697],
 [15],[11],[286],[291],[289],[14])

The least gaps over all 38 budgets are as follows.

#tbl((auto,)*9,
 [Rows $m$],[2],[3],[4],[5],[6],[7],[8],[9],
 [Least $a-b$],[1],[9],[8],[21],[12],[19],[15],[19])
#tbl((auto,)*9,
 [Rows $m$],[10],[11],[12],[13],[14],[15],[16],[17],
 [Least $a-b$],[16],[15],[6],[1],[1],[1],[1],[1])

These are lower bounds on the improvement in searchable width. An entry of one suffices even if neither of the two true maxima is known.

#br()
= 8. Strategies on infinite intervals

For a vector $c$ let $B_c(x)=sum_j c_j binom(x,j)$, with $j$ starting at zero. For $x=k-k_0>=0$ the following deficits $B_c(x)$ are attainable.

#tbl((auto,)*6,
[Rows],[$k_0$],[$c_0$],[$c_1$],[$c_2$],[$c_3$],
 [9],[48],[14327],[993],[45],[1],
 [10],[36],[8600],[886],[60],[2],
 [11],[48],[32809],[2480],[123],[3],
 [12],[38],[17990],[1828],[122],[4],
 [13],[34],[14285],[1686],[131],[5],
 [14],[48],[64171],[4885],[244],[6],
 [15],[48],[77165],[5805],[291],[7],
 [16],[48],[96163],[7327],[366],[9])

Section 9 proves equality in the first four lines. For the last four we use only attainability. The nine-row polynomial equals $k+binom(k-2,2)+binom(k-4,3)$.

== Reading a strategy

In #raw("formulas/") a test prescribes each selected row count and the four coefficients of the selected deficit. Subtract from the parent to get the remaining deficit. Use the traversal of §6. For nine rows the records have explicit trees with starts 48, 49 and 50 and step three. They may replace a block by a harder one with a smaller deficit, since we can delete surplus columns. All other records use step one.

The sixteen-row opening selects seven rows. Its two column pieces have deficit vectors
$ (45779,2961,164,6), quad (50384,4366,202,3). $
They sum to the last line of the table. Its record contains 280 tests, 35 single-rectangle leaves and 526 star-forest leaves, the latter including empty states.

#br()
= 8.1. Checking every budget at once

Let $z>=0$ count steps from a record's start. Every block deficit stays coefficientwise between zero and the root expression in $z$. The checker also verifies that every coefficient of the root is less than $2^t$ at each node with starting budget $t$. Consequently every component deficit is bounded by
$ 2^t sum_(j=0)^3 binom(z,j)<=2^(t+z). $
The same comparison applies after the piece is passed to a child at one fewer test. Both pieces of every positive-height parent occur somewhere in the children. Thus these are legal partitions even for step one.

== Closing the branches

Every star subset in §1 gives a polynomial inequality of degree at most three, because there are at most sixteen stars. The checker verifies the coefficients in the binomial basis in $z$. For the sixteen-row strategy alone this entails 77,710 comparisons.

For a single rectangle all remaining budgets start at 14 or more. Through seven rows use the exact input polynomials. With step three the floor in the eight-row deficit stays on one residue class. With step one discard the nonpositive floor correction to obtain the sufficient deficit $2t^2-16t+44$ at remaining budget $t$.

A nine-row leaf starts at $t>=33$. For starts from 33 to 36 add 97 to its polynomial, from 37 to 46 add 95, at 47 add one and later add nothing. The finite plans through 47 fit each fixed allowance. The three records starting at 48, 49 and 50 close the rest using only smaller rows and stars. A ten-row leaf starts at 36 or later and uses §8.

#result[
Every check here compares cubic or lower degree polynomials. Four successive values determine all coefficients by forward differences. Nonnegative coefficients imply the required inequality at every nonnegative integer argument.
]

#br()
= 9. Necessary deficits on infinite intervals

For each of the 1,212 unordered lists $h$ of total height at most seventeen, including the empty list, interpolate $P_h(x)$ of degree at most four from $R_(40+i)(h)$ at $i=0,...,4$. At heights totaling at most sixteen its fourth coefficient vanishes.

#result[
*Claim.* $R_(40+x)(h)>=P_h(x)$ for every nonnegative integer $x$.
]

The base value agrees at zero. For every row choice in §2, the checker verifies nonnegativity of all five binomial coefficients of
$ P_M(x)+P_A(x)+P_B(x)-P_h(x+1). $
These 143,710 comparisons prove the claim by simultaneous induction. In particular, they cover row choices repeating $h$ in the mixed answer. The argument needs no prior assumption that the deficits follow polynomials.

== Two projections of an opening

Write $j<=m/2$ for the smaller count in the first row cut, $u=m-j$. Both column pieces occur with height $u$, in different answers. The mixed reply contains heights $u,j$ if $j>0$. Thus the necessary deficit is at least
$ max(2D_u(k-1), R_(k-1)((u,j))), $
where zero heights are dropped. This includes $j=0$, when both pieces must work on the original height.

For each first cut use $R$ also for the first term, at height $u$. The verifier checks that at least one of these projections gives the claimed deficit at heights 9 through 12 from §8. Use direct comparisons through $k=40$. Starting at $max(k_0,41)$ one of the two polynomial bounds works coefficient by coefficient. This proves the four equalities, including the twelve-row formula used on the next page.

For transfer through twelve rows take exact deficits on both sides. At thirteen and fourteen take $P_((m,))$ for the necessary deficit at $m$ and the construction at $m-1$. At fifteen the two opening projections of this section dominate $(67832,5344,276,7)$ in the basis at $k=48+x$. Use twice the larger height for $j<=3$ and the mixed list otherwise.

#br()
= 9.1. The final two comparisons

Let $k=48+x$ with $x>=0$. For sixteen rows choose the following bound for each $j$ from §9. All vectors refer to this common origin.

#tbl((auto,)*6,
[$j$],[Bound],[$c_0$],[$c_1$],[$c_2$],[$c_3$],
[0],[Twice the larger],[119338],[10256],[578],[16],
[1],[Twice the larger],[109418],[9264],[514],[14],
[2],[Twice the larger],[98506],[8208],[448],[12],
[3],[Twice the larger],[86538],[7086],[380],[10],
[4],[Twice the exact twelve],[78340],[6140],[316],[8],
[5],[Mixed],[80335],[6251],[319],[8],
[6],[Mixed],[84045],[6446],[324],[8],
[7],[Mixed],[86269],[6563],[327],[8],
[8],[Mixed],[87010],[6602],[328],[8])

For $j=4$ the unrefined two projections give constants 73,448 and 74,972, both below the fifteen-row strategy's 77,165. Using the proved twelve-row formula at $k-1$ brings the constant to 78,340 and makes every coefficient sufficient. Subtracting the fifteen-row costs from this common lower bound gives
$ (1175,335,25,1). $

For seventeen use the one-block polynomial $P_((17,))$ directly. Its coefficients at $k=40+x$ are $(43843,5629,533,33,1)$. Shifting to 48 gives $(105717,10873,825,41,1)$. The difference from the attainable deficit on sixteen rows is
$ (9554,3546,459,32,1). $

#result[
Both vectors have positive constants and nonnegative higher coefficients. The verifier also checks every height on $k=48+i+3z$ for $i=0,1,2$, to keep the eight-row floor term on one residue. Together with §§6–7 this proves the theorem for every budget.
]

#br()
= 10. Reproducing the proof

Run #raw("python3 -B verify.py") with Python 3.9 or later. Only the standard library is needed. For a faster computation of §2, the package includes a second implementation. Compile it with a C++17 compiler and pass the resulting executable to the verifier.

#raw("c++ -std=c++17 -O3 weights.cpp -o weights\npython3 -B verify.py --engine ./weights\npython3 -B move.py 17 11",block:true)

Add #raw("--compare") to the engine command to recompute all 1,239,120 bounds in both languages and require equality. The C++ implementation indexes lists by the multiplicity of each height and weight, using a final digit for the one possible block taller than half the height limit. Identical row choices on identical blocks permit sorting the allocations of each kind of piece separately. The two kinds affect different column pieces, and the three projected lists forget their order. Both implementations evaluate the same lower bounds.

== Exclusion data

Each gzip file is a JSON list. Enumerate row choices in lexicographic order keeping the earlier of each complementary pair. A simple exclusion consumes nothing. Otherwise read one entry. A null requests the latest mixed child. An integer $3j+s$ requests a child of test $j$, counting from zero on the current list. Slots 0, 1, 2 denote replies 2, 0, 1 in this encoding.

An array consists of quadruples $(j,s,q,c)$. Multiply the corresponding inequality by the positive integer $c$. For ordinary codes read $q$ in base three, least significant digit first, to get weights. Zero omits a block. Codes $1" "234" "567" "891+i$ below two billion use §3 at block $i$. At two billion or above subtract two billion and read the weights in base 256, least significant first, for §4.1. Sum and fold as in §5.

The transcript also includes the #link(prior)[ten-row theorem and opening checks] inherited from the earlier package. The present argument uses its constructions, with no need for optimality at short budgets. The checker needs no numerical optimization software.

