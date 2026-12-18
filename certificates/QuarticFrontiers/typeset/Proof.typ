#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:7pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Five quartic frontiers for adaptive search",number:"2611.09076",running:"Fixed shores",field:"Quantitative group testing",source:fixed,written:gh+"cc591533bf9dc610b965eb6c21cf14eec9768c39/certificates/TenRows")
#set text(size:14.75pt)
#set par(leading:.75em,spacing:1.04em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)

= Five quartic frontiers for adaptive search

Two disjoint sets contain one hidden item apiece. A test selects any subset of their union and counts the hidden items in it. Later tests may depend on the replies. Let $n(k,h)$ be the largest number of columns searchable with $h$ rows in at most $k$ tests, taking zero if no positive width works. Fixing the hidden row leaves at most two possible replies per test, so $n(k,h) <= 2^k$. Write $D_h (k)=2^k-n(k,h)$.

#result[
*Theorem 1.* For each row of the table below and every integer $k >= K$, the exact deficit is
$ D_h (k)=P_h (k)=sum_(i=0)^4 c_i binom(k,i). $
Every strategy attaining this width begins with the indicated division of the rows. For each $h$ a single fixed tree of row cuts suffices throughout its entire interval.
]

#tbl((auto,)*8,
  [$h$],[$K$],[First split],[$c_0$],[$c_1$],[$c_2$],[$c_3$],[$c_4$],
  [17],[241],[$1+16$],[313],[$-111$],[33],[$-7$],[1],
  [18],[155],[$2+16$],[5926],[$-1183$],[194],[$-24$],[2],
  [19],[195],[$2+17$],[10942],[$-2170$],[348],[$-41$],[3],
  [20],[150],[$3+17$],[16718],[$-3258$],[510],[$-58$],[4],
  [21],[126],[$4+17$],[22502],[$-4347$],[672],[$-75$],[5])

The values of $K$ are sufficient starting points. We also prove $D_h (k) >= P_h (k)$ for all five sizes from $k=33$. This addresses the lower coefficients and the finite prefix question in #link(fixed+"#page=8")[Karpelevitch, §5.2] for these sizes.

#result[
*Theorem 2.* If $k>=100$, $2<=m<=21$ and $n>=m$, searchability of $n times m$ in $k$ tests implies searchability of $(n+1) times (m-1)$ in $k$ tests.
]

This proves a range of #link(paper+"#page=9")[Conjecture 5.1]. Both proofs are computer-assisted. The finite checks and all strategy data accompany this paper.

#pagebreak()
= 1. How a test shares its columns

A state is a disjoint list of rectangular blocks. A possible pair lies in one block, and each row in that block can occur with every column there. Descendants on a given answer again have disjoint row sets and disjoint column sets. Restricting a strategy to any subset of possible pairs preserves searchability.

With $t$ tests left, a block of positive height and width $w$ has deficit $d=2^t-w$. This is nonnegative by the fixed-row argument. We retain blocks of zero width and omit blocks of zero height. At a test with $t>=1$, let $p,q$ count the selected and unselected rows in a block, and $x,y$ the two corresponding column counts. Set
$ a=2^(t-1)-x, quad b=2^(t-1)-y. $
Both pieces occur somewhere with a positive height, so $a,b>=0$ and $a+b=d$. In each entry below the first coordinate is a height, the second a deficit.

#tbl((auto,)*3,
  [Reply],[Surviving pieces],[Description],
  [2],[$(p,a)$],[Both items selected],
  [0],[$(q,b)$],[Neither selected],
  [1],[$(p,b), (q,a)$],[One selected])

== A lower bound that counts each piece once

Take all pieces on reply 1. If $p$ and $q$ are positive, these already use both column deficits. If $q=0$, add the piece on reply 2. If $p=0$, add the piece on reply 0. Thus every variable $a,b$ from every block enters the sum exactly once.

Call the three resulting height lists $A,B,M$, in reply order 2, 0, 1. In $A$ and $B$ we retained only blocks whose rows all went to one side. A lower bound on the sum of deficits in each retained list can be added across the three lists. This use of disjoint variables is essential because the original children share columns.

For example, split a block into row groups of 17 and four. The mixed list contains $(17,b)$ and $(4,a)$. Its total deficit alone is the parent deficit. The two pure answers still impose constraints on the very same $a$ and $b$.

#pagebreak()
= 2. The finite recurrence

Write $h=(h_1,...,h_s)$ for a nonincreasing list of positive heights, allowing the empty list. Define $F_t (h)$ to be a lower bound on the sum of deficits in any searchable state with this profile. At zero tests at most one pair can remain, and it must occur in a block of height one. Hence take
$ F_0(h)=s- bold(1)_{1 in h}. $

For every positive $t$ use the preceding rule on each row choice $0<=p_i<=h_i$. The default recurrence is
$ F_t (h)=min_p ( F_(t-1)(A) + F_(t-1)(B) + F_(t-1)(M) ). $
The empty list has bound zero. The sole special rule, for the one-block list of height four, is
$ F_t ((4))=min(2 F_(t-1)((3)), F_(t-1)((2,2))). $
If one row group has at least three rows, each column piece occurs with that group on some answer. Retain three rows there for each piece. Otherwise the mixed answer has two blocks of height two. This proves the special rule. Induction on $t$ now proves validity of all the bounds, including at tests that leave every row group intact.

== Exhausting the choices

For equal heights enumerate the selected row counts in nondecreasing order. A simultaneous complement of every selection exchanges replies 0 and 2. Sort the complemented counts within each group again and keep the lexicographically smaller representative, including ties. Identical triples of sorted lists give the same inequality.

For each total from 0 to 21, generate all partitions by taking a positive first part no larger than the previous one and recurring on the remainder. This gives 3,506 profiles, 1,147,990 representative choices and 722,274 distinct triples counted within their respective profiles. The last two counts include the choices generated at height four before applying its special rule.

#pagebreak()
= 3. Extending a finite table to infinity

For a vector $u=(u_0,...,u_4)$ write $[u](x)=sum_(i=0)^4 u_i binom(x,i)$. Set $u_5=0$ and $(S u)_i=u_i+u_(i+1)$. Pascal’s identity gives $[S u](x)=[u](x+1)$. Componentwise order implies order of values at every nonnegative integer.

As an example, on $(17,4)$ the computed vector at 100 is
$ (10892930, 518025, 18347, 430, 5). $
One shift gives $P_21 (102+x)$ in the same basis, as needed for the mixed answer of the optimal first test.

== A simultaneous induction

Compute §2 through 104 tests. For each profile let $f_h$ be the five initial forward differences, of orders zero through four, of $F_(100+x)(h)$ at $x=0$. These samples propose a polynomial. To certify it, #raw("induction.py") checks
$ f_A+f_B+f_M >= S f_h $
componentwise for *every* default transition. For the exceptional list it checks both
$ 2 f_((3)) >= S f_((4)), quad f_((2,2)) >= S f_((4)). $

#result[
*Lemma.* For every profile of total at most 21 and every integer $x>=0$, the sum of deficits of a state searchable in $100+x$ tests is at least $[f_h](x)$.
]

At $x=0$ use $F_100(h)$. Assuming the claim at $x$, apply the appropriate rule to the first test at $x+1$. Each retained list has total at most 21, so its bound at $x$ is available. The checks above give at least $[S f_h](x)$ for every possible test. This closes the induction.

== Evaluation order

The checker processes smaller totals first, and longer lists first within a total. When some row group splits internally, $M$ has more blocks and the pure totals decrease. Otherwise $M=h$ and a pure list may also equal $h$. Such references only use the preceding test budget, already available in the same table.

#pagebreak()
= 4. Ruling out the other openings

Denote the smaller first row count by $j$, allowing zero, and the specified smaller count on page 1 by $a$. If $j<a$, both column pieces can be restricted to $h-j$ rows on their respective answers. Use $2 F_(k-1)((h-j))$. For $j>=a$ use the mixed list $(h-j,j)$ with one test used.

== The one exceptional comparison

For 21 rows with $j=3$ inspect the next test on the mixed list $(18,3)$. Up to complement there are 38 choices of selected counts $(u,v)$. In 36 of them use §1 at this test. The exceptions are $(1,0)$ and $(1,3)$. For either use, at budget $k-2$,
$ F((17,3)) + F((17)) + F((3)). $
Indeed the mixed answer contains the 17-row piece together with a three-row piece. Their opposite column pieces occur with 17 and three rows on pure answers. Restrict to each of those pieces separately, even if they lie on the same answer. This uses all four deficits exactly once.

== Comparisons checked

Use the finite recurrence for $33<=k<=101$. For $k=102+x$ use $S f$ after one test and $f$ after two. Subtract $P_h (k)$ in each comparison. The table gives the smallest margin over $j!=a$, including every second cut when needed. The last column is the minimum constant coefficient at 102. The other four coefficients are all nonnegative.

#tbl((auto,)*3, [Rows],[33 to 101],[102 onward],
[17],[1473],[27900], [18],[1531],[28096], [19],[1651],[31666],
[20],[1626],[31572], [21],[90],[49493])

At $j=a$ every finite margin is nonnegative and the polynomial margin is identically zero. Thus $P_h$ is necessary throughout, and equality forces the indicated opening.

#pagebreak()
= 5. The attaining strategies

For a block with one row call its incident pairs a star. We use the following theorem of #link(star+"#page=2")[Karpelevitch, Theorem 1.3]. A disjoint list of at most 29 stars can be searched in $t$ tests if for each subset of $j$ stars the sum of its deficits is at least
$ L_j (t)=sum_(i>=0) max(j-2^i,0) binom(t,i). $
Our lists have at most 21 stars. This is the external sufficiency theorem used at the leaves. Discarding zero-width stars preserves all the required inequalities on the remaining subsets.

== Reading the construction files

For $j<=21$ the degree of $L_j$ is at most four. Each JSON file starts with the five coefficients of the root deficit. The variable is $x=k-b$, with $b=K$ for an exact strategy and $b=100$ for a transfer strategy. Stop when all heights are one. At any other node, for each block in order, read one entry $[p,u]$. It specifies the selected row count and the five coefficients of the selected column deficit. If the parent vector is $d$, the opposite vector is $d-u$.

Apply the table on page 2, keeping parent order and putting the selected rows first within each mixed pair. Visit the subtrees in order 2, 0, 1. Every internal test splits at least one row group, and each path has length at most the root height minus one.

== Legality for every budget

At depth $l$ check that every coefficient of every deficit is an integer between 0 and $2^(b-l)$. The assigned deficit therefore lies between 0 and $2^(b-l+x)$ because $sum_(i=0)^4 binom(x,i)<=2^x$. Both widths are legal, and the two sum to the parent width by construction. Choose any subsets of the designated sizes. Their shared values are used on all answers.

#pagebreak()
= 6. Checking the leaves

At a leaf at depth $l$, take forward differences of $L_j (b-l+x)$ up to order four. These give its exact polynomial since $j<=21$. For each coefficient separately sort the star deficits by that coefficient and sum the $j$ smallest entries. Compare with the corresponding coefficient of $L_j$.

A fixed subset of $j$ stars pays at least each of those sums. Thus this check suffices even if the minimizing subset varies across coefficients. Multiplying by the nonnegative binomial functions and adding gives the required inequality for every subset at every $x>=0$. Apply the theorem on page 6, then work backwards up the tree.

#tbl((auto,)*5,
 [Rows],[Depth],[Tests in tree],[Leaves],[Entries],
 [17],[16],[501],[1003],[1670],
 [18],[17],[546],[1093],[1930],
 [19],[18],[957],[1915],[3303],
 [20],[19],[1005],[2011],[3572],
 [21],[20],[1184],[2369],[4361])

== A concrete opening for 21 rows

At $k=126$ the maximum width is $2^126 - 30399905$. Choose 17 rows and $2^125 - 9445059$ columns. The complementary four rows have $2^125 - 20954846$ columns on reply 0. Reply 1 pairs each row group with the opposite columns.

For every $x=k-126>=0$, the root and the selected column deficit have respective coefficient vectors
$ (30399905, 1117200, 30597, 555, 5), $
$ (9445059, 553968, 15334, 181, 2). $
The other entries are read in the same manner. The five files give the root polynomials on page 1 and attain the bounds from §4. This proves Theorem 1.

#pagebreak()
= 7. Transferring one item

For $k=100+x$, let $B_m$ bound the deficit below on $m$ rows. For $2<=m<=16$ take $[f_((m))](x)$ from §3. For $17<=m<=21$ take $P_m (k)$, valid from 33 tests by §4.

For $m-1$ rows take the deficit $A_(m-1)$ in the corresponding transfer file, verified by §§5–6. For one row simply take zero by binary search. In each case the five coefficients of $B_m-A_(m-1)$ are nonnegative, with the following positive constants.

#tbl((auto,)*6,
 [$m$],[Gain],[$m$],[Gain],[$m$],[Gain],
 [2],[1],[9],[128520],[16],[2920],
 [3],[99],[10],[102565],[17],[1845316],
 [4],[98],[11],[117106],[18],[437845],
 [5],[4654],[12],[109095],[19],[184426],
 [6],[4366],[13],[96690],[20],[765558],
 [7],[3984],[14],[80637],[21],[1106023],
 [8],[3508],[15],[44106],[],[])

If $n$ columns are searchable with $m$ rows, then
$ n+1 <= 2^k-B_m+1 <= 2^k-A_(m-1). $
Restrict the given construction on $m-1$ rows to the desired $n+1$ columns. This proves Theorem 2. The unrestricted conjecture is outside this result.

== Reproducing the proof

Run #raw("python3 -B verify.py") with Python 3.9 or newer in this directory. The program uses only the standard library. It generates the profiles and transitions, verifies both inductions and all opening comparisons, and consumes every entry of the 24 strategy files. The complete transcript is in #raw("verification.txt").

Numerical optimization helped find the trees. All certificate checks use exact integers. The bound on star forests is the only external sufficiency result used.

