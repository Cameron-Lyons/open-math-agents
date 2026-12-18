#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let frontier = gh+"3bd844c5360e6c8ae7d8dcd37228f46194628bc1/certificates/NineTestFrontier"
#let prev = gh+"60367160fcedcc0232826c9a3557c91b75c71192/certificates/AdaptiveSearch"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:8pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Ten rows at every budget and transfer through fifteen rows",number:"2611.09076",running:"Adaptive search",field:"Quantitative group testing",source:fixed,written:frontier)
#set text(size:14.5pt)
#set par(leading:.73em,spacing:1em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)

= Ten rows at every test budget

Two disjoint sets contain one defective item apiece. A test chooses any subset of their union and counts the defective items in it. The choice may depend on every earlier count. With $h$ items in the first set, let $n(k,h)$ be the largest size of the second set for which $k$ tests always suffice. Give it value zero when no positive size works.

Fixing the first defective leaves at most two possible replies at every step. Thus $n(k,h) <= 2^k$. We state the answer in terms of the deficit
$ D_h (k) = 2^k - n(k,h). $

#result[
*Theorem 1.* For ten rows, the table on the next page gives every value through 35 tests. For $k = 36 + x$, $x >= 0$, the exact answer is
$ D_10(k)=8600 + 886 x + 60 binom(x,2) + 2 binom(x,3). $
The cubic starts sharply at 36. For ten tests the maximum width is *898*. Every optimum splits the rows *3 and 7* for $10 <= k <= 27$, then *2 and 8* for all $k >= 28$.
]

We prove the 26 finite cases before the cubic takes over and give a single check of both the widths and the forced splits. This addresses the fixed-size question in #link(fixed+"#page=8")[Karpelevitch, §5.2].

#result[
*Theorem 2.* Let $n >= m > 1$ and $m <= 15$. If $n times m$ can be searched in $k$ tests, so can $(n+1) times (m-1)$ in the same budget.
]

This extends the range $m <= 10$ of the #link(prev)[earlier transfer proof]. The general form of #link(paper+"#page=9")[Conjecture 5.1] remains open here. Sections 1–7 prove the first theorem. Section 8 derives the second.

The argument separates the choice of rows from the choice of columns. Once the row counts are fixed, every possible column count obeys a short list of linear inequalities. The proof files retain the integer combinations that exclude all wider strategies.

#pagebreak()
= 1. The ten-row values

For $k=0,1,...,9$, in order, the maximum *widths* are
$ 0, 0, 0, 0, 4, 12, 33, 82, 189, 419. $
These are entries or transposes of the earlier rectangular frontiers. For every larger budget below 36 use the following *deficits*. Here $a$ is the smaller side of the row split in the first test of *every* optimal strategy.

#tbl((auto,)*6,
 [$k$],[$D_10(k)$],[$a$],[$k$],[$D_10(k)$],[$a$],
 [10],[126],[3], [23],[1756],[3],
 [11],[165],[3], [24],[2033],[3],
 [12],[214],[3], [25],[2360],[3],
 [13],[274],[3], [26],[2704],[3],
 [14],[346],[3], [27],[3105],[3],
 [15],[429],[3], [28],[3542],[2],
 [16],[525],[3], [29],[4005],[2],
 [17],[635],[3], [30],[4528],[2],
 [18],[760],[3], [31],[5073],[2],
 [19],[918],[3], [32],[5673],[2],
 [20],[1083],[3], [33],[6337],[2],
 [21],[1276],[3], [34],[7029],[2],
 [22],[1495],[3], [35],[7801],[2])

At 35 tests polynomial extrapolation gives $8600-886+60-2=7772$. The true deficit is 29 larger. At 36 tests the width is $2^36-8600=68\,719\,468\,136$.

== Inputs from earlier results

We use #link(paper)[arXiv:2609.38489, Appendix C.1] through eight tests and the #link(frontier)[nine-test rectangular frontier] at nine. The file #raw("bounds.txt") records these widths for all row counts at most the width, in increasing row order. For a larger row count $h$, count the entries at least $h$ to recover the width by transposition. For at most eight rows we use #link(fixed+"#page=10")[arXiv:2611.09076v2, Supplement S1], including its continuations.

#pagebreak()
= 2. What a test does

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

For the converse we use the theorem for at most sixteen stars in #link(star)[arXiv:2609.38284v2, Appendix A.2]. Our explicit strategies use at most fourteen. Empty components can be kept in these tests since $L_(j+1)(t)-L_j (t)<=2^t$. The necessary inequalities apply also to subfamilies of stars in larger states.

#pagebreak()
= 3. Lower bounds on total deficit

Let $h$ now be a list of positive heights and let $S$ denote its total deficit. Write $R_t (h)$ for the following lower bound. The empty list costs zero. At $t=0$ the cost is the length of $h$ minus one if any height equals one, and the length otherwise. At most one hidden pair can remain.

For a row choice form three lists. The mixed list $M$ contains every positive part of every row split. The lists $A$ and $B$ contain the pure-answer blocks from *unsplit* parents only, in replies 2 and 0 respectively. Set
$ R_t (h)=min ( R_(t-1)(M)+R_(t-1)(A)+R_(t-1)(B) ), $
with the minimum over row choices. Each column piece is counted exactly once. This proves $S>=R_t (h)$ by induction.

== Allowing two units of weight

For positive weights $w_i in {1,2}$ on the blocks let $W_t (h,w)$ bound $sum_i w_i d_i$ from below. Use exact input widths on single rectangles whenever available. At zero tests subtract the largest weight on a singleton row from $sum_i w_i$, subtracting zero if there is no singleton. For stars use $L_s (t)+L_b (t)$ with $s$ stars, $b$ of weight two.

For a fixed row choice give each column piece of block $i$ exactly $w_i$ units. Distribute the units in all integer ways over its appearances in the three children. Delete zero weights. Each distribution gives a valid bound by summing the three child bounds. Take the maximum over distributions and the minimum over row choices.

For uniform weights two, round the bound up to an even integer and divide by two to obtain the unit bound $U_t (h)$. For a mixture also take the maximum with $U_t (h)+U_t (h_2)$, where $h_2$ retains just the doubled blocks. All updates are valid by integrality and restriction. The verifier handles each list at all budgets, in order of increasing total height, then decreasing length, then uniform weights before mixtures. If any block splits, each child with unchanged total height has more blocks. Otherwise a child can repeat the parent list at one fewer test. This justifies the order.

#pagebreak()
= 4. A distinguished block

The exclusions at 32 and 34 tests need an additional inequality. Consider one block of height $r$ beside a list $h$. Put $R=R_t (h+r)$, where $+$ on lists denotes concatenation. If $S=R$, we will lower-bound the distinguished deficit $d$ by $C_t (r,h)$. Use $R_t ((r,))$ when $h$ is empty, $t=0$ or $r=1$.

Otherwise choose rows in $h$, forming $M,A,B$ as before, and split $r=u+v$. Write $q=t-1$. Insert the positive parts into $M$ and insert $r$ into the appropriate pure list if unsplit. Keep the choice only if the three resulting $R_q$ costs sum to $R$.

#result[
Each retained group must attain its own $R_q$ cost. All three bounds sum to $R$, the assumed total, and each piece occurs once in this sum.
]

If $v=0$, use $C_q (r,M)+C_q (r,A)$. If $u=0$, replace $A$ by $B$. If both parts are positive, the pieces $x$ and $y$ of §2 satisfy
$ x &>= max(C_q (v,M+u), R_q (A+u)-R_q (A)), \
  y &>= max(C_q (u,M+v), R_q (B+v)-R_q (B)). $
For example, the selected piece occurs on $v$ rows in the mixed group. It also occurs on $u$ rows beside $A$ in reply 2, and $A$ itself costs exactly $R_q (A)$. This proves both bounds on $x$. Use the larger of the sum of the two displayed bounds and $R_q ((u,v))$. Minimize over retained choices to define $C=C_t (r,h)$.

Let $P$ be the §3 bound on $S+d$. With $N=max(1,1+R+C-P)$ we have
$ N S+d >= N R + C. $
When $S=R$ this was just proved. Otherwise $S>=R+1$ and $N S+d >= (N-1)(R+1)+P$. This last expression is at least $N R+C$ by the definition of $N$.

#pagebreak()
= 5. Excluding the next column

Fix a proposed deficit $D$ from §1. A wider solution would, by deleting columns, give a strategy at deficit $D-1$. We rule it out by enumerating row counts. Complementing a query exchanges 2 and 0 and preserves 1, so only the lexicographically earlier of each complementary pair is needed.

At any test, charge every column piece once. One choice uses the full mixed answer and the two unsplit pure subfamilies. Another uses both full pure answers and the pieces of the mixed answer absent from them. Sum the three $U$ bounds for each choice. If continuing into the mixed answer, keep the two unsplit pure costs from the first choice as already paid. Their sum over successive mixed edges is disjoint from the current pieces. Dropping those costs on a pure edge is safe since any single child uses each column piece at most once.

== Positive integer combinations

If these simple bounds do not suffice, the record can request another test at any child already exposed. Every putative strategy must specify a continuation at that child. Alternatively the record gives an integer combination of inequalities from §§3–4 on children of the tests so far. Subfamilies may be used. Add all the inequalities, aligning identical piece variables.

Starting at the last test, replace the terms $a x + b y$ for each parent component by $max(a,b) d$, using $x,y>=0$ and $x+y=d$. Accumulate the new coefficients at the earlier test that produced that component. Repetition ends with $c d_"root" >= L$. A leaf is accepted only if $L>c(D-1)$.

#result[
*Coverage.* Every choice at an expanded test is either eliminated immediately, eliminated by a sum, or followed by a complete enumeration at a new child. This proves exclusion by induction up the finite record. All column counts are covered by the inequalities. To exclude a particular first split even at equality, start with that split alone and replace $D-1$ throughout by $D$.
]

#pagebreak()
= 6. The finite certificates

Consider ten tests. To search 898 columns choose three of the ten rows and 442 of the columns. The two deficits at nine tests are 70 and 56. The children are shown here with *widths*.

#tbl((auto,)*3,
 [Reply 2],[Reply 0],[Reply 1],
 [$3 times 442$],[$7 times 456$],[$3 times 456 quad + quad 7 times 442$])

The plus sign denotes a disjoint union. The two pure answers fit the nine-test table. For the mixed answer, #raw("plans/10.json") gives the rest of the cuts. The full strategy has 37 internal tests above its terminal subproblems. Only one branch is followed in a run.

For an exclusion at 899 columns we must contradict a total deficit of 125. The two sums of §5, taking the better for each first cut, give the second row below. For a split of $a$ rows from $10-a$, *both* column pieces occur with height $10-a$, though in different answers. This gives the third row from the nine-test frontier.

#tbl((auto,)*7,
 [Rows $a$],[0],[1],[2],[3],[4],[5],
 [Simple bound],[186],[101],[106],[120],[127],[128],
 [Larger height twice],[186],[160],[130],[110],[78],[62])

Only the three-row cut needs further expansion. The complete record for this budget checks 231 integer combinations across nine expanded tests. At 18 and 19 tests even the single bound $U_k ((10,))$ suffices.

== Counts for the 26 budgets

The plans use 1,025 query nodes, 1,911 star leaves including empty states, and 165 other rectangle leaves. The 24 exclusion files expand 324 tests. The two simple sums, with the accumulated costs, close 22,140 row choices. A further 3,780 end in integer combinations. The checker recomputes all block lists, checks every width, and requires all records to be exhausted. This proves the finite part of Theorem 1.

#pagebreak()
= 6.1. Why the opening changes at 28

At each budget $10 <= k <= 35$, take the deficit $D$ in §1. Write $a$ for a competing first choice of rows, with $0 <= a <= 5$, and $b=10-a$. Put $t=k-1$. Use $u=U_t ((b,))$ and $v=U_t ((b,a))$, omitting a zero height. The two occurrences of $b$ and the mixed answer show
$ D >= max(2u,v). $
For 116 of the 130 competing choices, the right side exceeds the tabulated deficit. This includes the choice $a=0$ at every budget.

== Charging one column piece twice

Denote the deficits of the selected and remaining columns by $x$ and $y$. In the mixed child their respective heights are $b$ and $a$. The former has weight two in the next inequality. The pure child for answer 0 puts the remaining piece on $b$ rows. Hence
$ 2x+y >= W_t ((b,a),(2,1)), quad y >= u, $
$ 2D >= W_t ((b,a),(2,1)) + u. $
This eliminates $a=2$ for $15 <= k <= 23$. At 23 tests, for instance, the right side is 3,522 while twice the optimum deficit is 3,512.

#result[
*Five remaining cases.* Test $a=4$ at $k=20$ and $a=2$ at $k=24,25,26,27$. Use §5 with the specified first split and deficit $D$. The five files beginning with #raw("first-") expand 18 tests, closing 316 choices by direct sums and 40 by integer combinations.
]

The exhibited strategies attain the claimed width. Complementing the entire first test swaps the two pure replies. Thus either orientation of each listed split is possible. The claim fixes the row counts only. The proof for the infinite interval follows on the next page.

#pagebreak()
= 7. All larger budgets

For $c=(c_0,c_1,c_2,c_3)$ write $B_c (x)=sum_(j=0)^3 c_j binom(x,j)$. We prove the following deficit formulas on the indicated infinite intervals. The rows for 9, 11 and 12 support the transfer proof.

#tbl((auto,)*6,
 [Rows],[Start $k_0$],[$c_0$],[$c_1$],[$c_2$],[$c_3$],
 [9],[48],[14327],[993],[45],[1],
 [10],[36],[8600],[886],[60],[2],
 [11],[48],[32809],[2480],[123],[3],
 [12],[38],[17990],[1828],[122],[4])

Here $x=k-k_0$. At nine rows the same expression is $k + binom(k-2,2) + binom(k-4,3)$. All identities and inequalities below involve polynomials of degree at most three. The four entries can therefore be recovered exactly by forward differences at zero. Nonnegative entries suffice for nonnegativity on all nonnegative integers.

== A simultaneous induction for the upper bounds on width

For each of the 684 unordered lists $h$ of total height at most fifteen, including the empty list, interpolate $P_h (x)$ from $R_(40+i)(h)$ at $i=0,1,2,3$. We claim only $R_(40+x)(h)>=P_h (x)$. The value at zero is known. For every choice in §3, the checker verifies that all four coefficients of
$ P_M(x)+P_A(x)+P_B(x)-P_h (x+1) $
are nonnegative. These 51,719 checks prove the induction, including choices that keep the same row list.

For each first split $a<=r/2$, take the larger of $2 R_(k-1)((r-a,))$ and $R_(k-1)((r-a,a))$, omitting height zero. The first bound follows from the two pieces with the larger height. The second uses the mixed child. Up to $k=40$ compare directly. For $k>=max(k_0,41)$ at least one of the two corresponding polynomial bounds dominates the claimed deficit coefficient by coefficient after shifting the origin to this start. For ten rows and $a != 2$, the comparisons require an extra unit at every budget. This proves the forced split.

#pagebreak()
= 7.1. Strategies for the infinite intervals

The files in #raw("formulas/") give explicit strategies with polynomial deficits. At nine rows there are separate files for $k=48,49,50$ modulo three, with step three. All others advance by one. Let $z>=0$ count the steps from the corresponding start.

Each internal instruction specifies the row count and the four coefficients of the selected deficit. Subtract from the parent to obtain the other piece. For example, at ten rows the opening takes two rows. Its pieces have coefficient lists
$ (6595,477,56,1) quad "and" quad (2005,409,4,1). $
They sum to the required deficit. The checker follows all three replies. A restriction instruction may replace an easier block by a harder one of the same height and a smaller deficit. A solution there works on the requested block by deletion.

Every coefficient list stays between zero and the full root list, entry by entry. At a node starting with $t$ tests left, every root coefficient is less than $2^t$. Thus every component deficit is bounded by
$ 2^t sum_(j=0)^3 binom(z,j) <= 2^(t+z), $
which fits even for step one. This proves that the arithmetic describes genuine column partitions at every budget.

== Closing a branch

For star leaves, check every subset inequality of §2 coefficient by coefficient. For one rectangle use the fixed-row continuations in §1. All remaining budgets start at 14 or more. With step three the floor in the eight-row formula stays on one residue class. With step one use the sufficient deficit $2t^2-16t+44$ at budget $t$.

A nine-row leaf starts at $t>=33$. Add 97 to its expression for a start at 33–36, 95 at 37–46, 1 at 47 and zero later. The plans through 47 fit this fixed allowance. For starts at 48 or more the three files prove the formula using only smaller rows and stars. A ten-row leaf uses Theorem 1 from 36. This completes the strategy checks.

#pagebreak()
= 8. Moving one label

Write $m$ for the smaller shore. For a fixed $k$ suppose we have a necessary deficit $a$ at $m$ rows and a strategy of deficit $b$ at $m-1$ rows. When $a>b$, any searchable width $n$ at $m$ rows satisfies
$ n+1 <= 2^k-a+1 <= 2^k-b. $
Deletion gives the desired search. This argument needs only one direction of the bound at each height.

Through nine tests the earlier frontier verifies transfer directly. For each $m$ with $n(k,m)>=m$ check $n(k,m-1)>=n(k,m)+1$. Counting all smaller eligible widths, the comparisons cover 22,950 pairs over these budgets.

== Ten through forty-seven tests

Through eight rows use exact inputs. At larger heights start with $a=U_k ((m,))$. For $b$ use the nine-row plans, Theorem 1 and the strategies for 11–14 rows. The files beginning with #raw("bridge-") cover the budgets up to the starts of the polynomial strategies. Three lower bounds need the extra argument below.

#tbl((auto,)*8,
 [Rows $m$],[2],[3],[4],[5],[6],[7],[8],
 [Least $a-b$],[1],[9],[8],[21],[12],[19],[15])
#tbl((auto,)*8,
 [Rows $m$],[9],[10],[11],[12],[13],[14],[15],
 [Least $a-b$],[19],[16],[15],[6],[1],[1],[1])

== The three stronger bounds

#tbl((auto,)*6,
 [$m$],[$k$],[$U$],[$a$],[$b$],[Integer sums],
 [14],[10],[187],[190],[189],[12],
 [15],[10],[202],[211],[210],[697],
 [15],[11],[286],[291],[289],[14])

Apply §5 with $D=a$. These files expand 2, 8 and 2 tests in order. At ten tests, for example, fifteen rows allow at most $1024-211=813$ columns. The fourteen-row plan searches $1024-210=814$.

#pagebreak()
= 8.1. Transfer from 48 tests onward

For $m<=12$ use exact formulas on both sides. For $m=13,14$ use the lower polynomials from the induction in §7 on the larger height. The smaller height needs only an attainable strategy. For the additional heights the files in #raw("formulas/") use the following data, checked by §7.1.

#tbl((auto,)*6,
 [Rows],[Start],[$c_0$],[$c_1$],[$c_2$],[$c_3$],
 [13],[34],[14285],[1686],[131],[5],
 [14],[48],[64171],[4885],[244],[6])

In this table $B_c (k-"Start")$ is a *sufficient* deficit. For instance, at $k=48+x$ the induction for fourteen rows gives a necessary deficit with coefficients $(53357,4328,230,6)$. The thirteen-row strategy shifted to that origin has coefficients $(51630,3975,201,5)$. The difference is strictly positive for all $x>=0$.

== The last height

For fifteen rows use the two projections from the first split, as on page 9. When the smaller row part has size 0 through 3, take twice the bound on the larger part. For sizes 4 through 7, take the bound on the mixed answer. In the basis at $k=48+x$ all eight vectors dominate
$ (67832,5344,276,7). $
The smallest vector occurs for the split $4+11$. Each coefficient is strictly larger than the corresponding entry of the fourteen-row strategy.

#result[
For a uniform check including the floor at eight rows, the program writes $k=48+i+3z$, $i=0,1,2$. In each case a lower bound on $a-b$ has a positive constant and nonnegative higher coefficients in the binomial basis in $z$. This completes Theorem 2.
]

#pagebreak()
= 9. How to audit the computation

Run #raw("python3 -B verify.py") in the certificate directory with Python 3.9 or later. Add #raw("--ten") for Theorem 1 alone. The program uses only the standard library. Its arithmetic for the claims consists of exact integers. Run #raw("python3 -B ten.py 10") to evaluate a budget or #raw("python3 -B ten.py --width 899") to invert the table.

== Constructions

Each finite record gives the permitted terminal height, a stream of row decisions and a stream of deficits beginning with the root. In each nonterminal state read one decision and two piece deficits per block, in order. Follow replies 2, 1, 0 in preorder. Within reply 1 put the selected rows first for each parent. Stop at stars or a single rectangle within the permitted height. The nine-row file uses a string of digits and an implicit terminal height of eight. The files for infinite intervals use the same order or an explicit tree with labelled states.

== Exclusions

Read each gzip file as a JSON list. Enumerate row choices in lexicographic order after the complement test. A simple exclusion consumes nothing. Otherwise read one entry. A null requests the latest mixed child. An integer $3j+s$ requests a child of the $j$th test on the current list, counting from zero. *For these pointers and inequalities*, slots 0, 1, 2 denote replies 2, 0, 1 respectively. Each child is expanded at most once along a path.

An array consists of quadruples $(j,s,q,c)$. Multiply the inequality on the given child by the positive integer $c$. Read $q$ in base three, lowest digit first, to get the weights, with zero omitting a block. Codes $1\,234\,567\,891+i$ use §4 at block $i$. Sum and fold as in §5. The checker rejects incomplete or surplus data.

#result[
The proof is computer-assisted. The data include witnesses for existence and for impossibility. Discovery used numerical optimization. Verification reconstructs the choices and proves the stated inequalities without trusting any optimization result.
]

