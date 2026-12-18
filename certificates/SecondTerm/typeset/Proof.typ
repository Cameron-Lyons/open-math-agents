#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:7pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"The second term in fixed-shore search",number:"2611.09076",running:"Fixed shores",field:"Quantitative group testing",source:fixed,written:gh+"49be93ea1c716b32fb2e488d2e740150f4ced324/certificates/FiveAbove")
#set text(size:14.55pt)
#set par(leading:.72em,spacing:.96em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.53em,below:.53em)
#let br = pagebreak

= The second term in fixed-shore search

One item is hidden in each of two sets of sizes $H$ and $n$. A test selects any subset of their union and reports the number of hidden items selected. Future tests may depend on all earlier replies. Let $n(k,H)$ be the largest $n$ for which $k$ tests suffice in the worst case.

Fix $H>=5$. Write $C_i (k)=binom(k,i)$ and choose
$ H=P+z, quad P=2^d, quad 1<=z<=P, quad q=P/2. $
The deficit $D_H (k)=2^k-n(k,H)$ has leading term $z C_d (k)$ by #link(fixed)[Karpelevitch, Theorem 2]. Section 5.2 of that paper asks about the lower terms. We determine the next one throughout the first half of every such interval and one row beyond it.

#result[
*Theorem 1.* If $1<=z<=q+1$, then as $k$ tends to infinity,
$ D_H (k) = z C_d (k) + (q+2-z(P+1)) C_(d-1) (k) + O_H (k^(d-2)). $
One fixed finite tree of initial row choices attains both terms. The lower bound on the deficit allows arbitrary adaptive strategies.
]

For instance the two leading terms at 22 rows are $6 C_4 (k)-92 C_3 (k)$. An explicit strategy works with 400 tests on
$ 22 times (2^400 - 5,627,132,757). $
It selects five rows and $2^399-3,869,909,891$ columns first. This example gives an attainable width. The error term in Theorem 1 leaves the exact optimum at 400 tests undetermined.

The key estimate on page 4 tracks the separate row counts on the mixed reply. A single penalty function for each block works even when the strategy can keep those row counts unchanged for arbitrarily many tests.

The proof is analytic and self-contained. It also classifies first row splits to this order. The accompanying programs reconstruct examples and check finite instances of the inequalities.

#br()
= 1. Which first tests attain both terms?

Let $j$ be the smaller of the selected and unselected row counts. Say $j$ attains both terms if the best deficit with this first cut has the expansion in Theorem 1. The constants in the error may depend on the row count.

#result[
*Theorem 2.* In the range of Theorem 1 the complete list is
#tbl((auto, auto),
 [$z$], [Permitted $j$],
 [$1$], [$1,...,q$],
 [$2$], [$2,...,q$],
 [$3,...,q+1$], [$z-1,...,q$])
For $z=q+1$ and $q>=4$ include also $j=q-1$. Each listed cut works with a fixed finite tree of row choices ending in star forests.
]

For example, at 25 rows both $7+18$ and $8+17$ attain the first two terms. At 22 rows all four counts $j=5,6,7,8$ do. Lower terms can distinguish such openings.

== Bounds throughout the interval

Write $a=min(z,q+2)$, $b=min(z,q+1)$ and
$ W(t)=q+2-t(H+1-t). $
Define the normalized remainder by
$ R_H (k)=frac(D_H (k)-z C_d (k),C_(d-1) (k)). $
We prove
$ W(a)-[z=q+2] &<= liminf_(k -> infinity) R_H (k) \
 &<= limsup_(k -> infinity) R_H (k) <= W(b). $
In fact the inequalities before taking limits hold with errors $O_H (1/k)$. Brackets denote the indicator of the condition inside. For $z>q+1$ the gap is $z-2+[z=q+2]$. In this last range we leave the exact second term open.

#br()
= 2. Accounting for the three replies

A state consists of disjoint rectangular blocks. Each possible pair is an edge of the corresponding bipartite graph. In one of them both hidden items remain, and all pairs within each block are possible. Row sets are disjoint, as are column sets. Let $bold(h)=(h_1,...,h_s)$ list the positive row counts, of total $H$. Retain blocks of width zero. Fixing a row leaves at most two possible replies at each test. Thus with $k$ tests left every width $w_i$ is at most $2^k$.

Write $D=sum_i (2^k-w_i)$ for the cost of a feasible state. With the row counts specified we seek lower bounds on $D$. We may delete blocks or restrict rows and columns of a strategy.

== Count each column piece once

Put $K=k-1$. In a block split the rows into selected and unselected parts of sizes $x,y$. Write $2^K-u,2^K-v$ for the two column widths in that order. Each piece occurs on some reply at positive height, so $u,v>=0$. Their sum is the parent deficit. Write a block as (height, deficit).

#tbl((auto,auto,auto),
 [Reply],[Surviving pieces],[Pieces used in the sum],
 [2],[$(x,u)$],[Only if $y=0$],
 [0],[$(y,v)$],[Only if $x=0$],
 [1],[$(x,v), (y,u)$],[Both at positive height])

In all columns omit zero heights. The mixed reply 1 keeps all $H$ rows. A block divides internally if $x y>0$. A cut is strict when at least one block divides. The old blocks are those that do not divide. Denote the two lists of old blocks kept on the pure replies by $A,B$, and their row totals by $A_0,B_0$. Adding lower bounds for these two lists and the mixed list $M$ is valid by the table.

We will also use a second accounting. If we omit $(x,v)$ from mixed, we may keep $(y,v)$ on reply 0 alongside $B$. This change still uses $v$ just once. Interchanging the two sides gives the other version.

#br()
= 3. The estimate for a list of blocks

For $t>=0$ define
$ F_t (h)=sum_(r=2)^h min(t,r), quad Phi_t (bold(h))=sum_i F_t (h_i). $
When $h>=t-1$ and $h>=1$, for $t>=1$ this gives
$ F_t (h)=t h-C_2 (t)-1. quad (1) $
A division of $h=x+y$ into positive parts decreases $Phi_t$ by at least $min(t,h)$. The smallest decrease comes at $x=1$ or $y=1$, since the increments of $F_t$ are nondecreasing.

#result[
*Profile lemma.* For $H>=5$, use its own $d,P,q,z$ and $a=min(z,q+2)$. Every feasible state satisfies
$ D>= z C_d (k)+c(bold(h))C_(d-1) (k)-O_H (k^(d-2)), \
 c(bold(h))= H-q-Phi_a (bold(h)). quad (2) $
For two blocks both higher than $q$, when $z<=q+1$, one may increase $c$ by one.
]

== Initial sizes

Two rows cost at least one. At zero tests there is at most one edge, and at larger budgets mixed alone propagates this bound. For three rows the bound $k+s-1$ holds from zero. A division adds a mixed block. Without one a pure group contains at least two rows.

For four rows the bound is $2k+2s-5$ from one test. At one test the initial state has at most three edges, so $D>=2s-3$. A division adds at least one mixed block, paying the required increment two. Otherwise two groups of size two suffice, and a group of size at least three suffices when $K>=2$. At $K=1$ four rows cost at least two. One block has width zero, two blocks have combined width at most two, and with more blocks the edge bound suffices. Three rows in at least two blocks also cost two. If the groups are one and a single block of three, mixed has two blocks and costs at least two, and the three-row group adds one as required.

#br()
= 4. When the mixed list repeats

Prove (2) by induction first on $H$, then at fixed $H$ in descending order of $s$. An internal division adds a block on mixed, so that estimate is already available. We first control tests with no such division. Let $c$ include the extra one in the two-block case of the lemma. The proposed polynomial
$ T(k)=z C_d (k)+c C_(d-1) (k) $
has increment $z C_(d-1) (K)+c C_(d-2) (K)$, where $K=k-1$.

If one pure group has more than $P$ rows, its cost dominates this increment for large $K$. For a proper group this follows from induction. For a group of all $H$ rows, restrict to $H-1$. If $z=1$ this gives leading coefficient $q>1$ at degree $d-1$. Otherwise the degree is $d$.

If a group has fewer than $q$ rows and neither exceeds $P$, the other alone gives more than $z$ at degree $d-1$. It remains to consider totals
$ A_0=q+u, quad B_0=q+v, quad u+v=z, quad 0<=u,v<=q. $
Here $u,v$ are excess row counts. The cost of the first group at budget $K$ is at least
$ u C_(d-1) (K) + (A_0-q/2-Phi_u (A)) C_(d-2) (K) $
up to a loss of $O_H (K^(d-3))$ for $d>=3$, and with no loss for $d=2$ and large $K$. At $u=0$ use the leading term for $q$ rows. For $u>0$ the smaller profile lemma can only improve this bound by capping its parameter below $u$. At $d=2$ use the initial sizes.

Since $u,v<=a$, adding the estimates covers the required increment. In the strengthened case the two blocks have heights $q+u,q+v$ with $u,v>=1$ and $a=z$. The corresponding sums $F_u (q+u)$ and $F_v (q+v)$ are each strictly below their versions at $z$, by at least one on the final rank. This covers the extra one in $c$ as well.

#br()
= 5. When at least one block divides

Let $J=Phi_a (bold(h))-Phi_a (M)$, and let $R$ be the total height of all dividing blocks. At degree $d$ mixed already pays $z$. At degree $d-1$ the change to budget $K$ costs $z$ units, and the change of profile returns $J$. By induction the old groups contribute at least
$ (A_0-q)_+ +(B_0-q)_+ >= (z-R)_+ $
units at this degree, up to errors of order $k^(d-2)$. A proper old group above $P$ rows already gives a strict improvement at degree $d$.

If $a=z$, we have $J>=min(z,R)$ by §3. In the strengthened case two divisions give at least $2z$ because both heights exceed $q$ and $z<=q+1$. For one division the other block gives at least one unit on pure. Thus the strengthening also holds.

== The cap at $q+2$

Suppose $z>a=q+2$. If no dividing height exceeds $a$, then $J>=R$. If two heights exceed $a$, then $J>=2a>z$. If just one does and both its parts have size at least two, its contribution is at least $2a-2>z$. Indeed a two-row part minimizes the decrease under this restriction, and the last two increments of the old block are both $a$.

The remaining division is $h=1+(h-1)$ with $h>a$. Let $r=R-h$ and put the singleton on the $A$ side. Then $J>=a+r$. If $A_0+r>=z-2$, the old group $A$ covers any shortage, since $a=q+2$.

Otherwise use the changed accounting in §2. Mixed without the singleton has $H-1$ rows. On the other pure answer keep $h-1$ with $B$, for $H-1-A_0-r$ rows. The leading coefficients sum to
$ (z-1)+(z-1-A_0-r)>z. $
Both totals are smaller than $H$, so this finishes the strict comparison.

#br()
= 6. Error control and the first test

For completeness let $E(k)$ be the minimum of $D-T(k)$ at the fixed profile over all feasible widths. A strict cut gives an error bounded below by $-C(k+1)^(d-2)$, by §5 and the earlier profiles. Without one, §4 gives at least
$ E(k-1)-C(k+1)^(d-3) $
for $d>=3$, or $E(k-1)$ for $d=2$ once $k$ is large. One constant suffices since there are finitely many row cuts. Iterate back to a strict cut or a fixed initial budget. The sum of the errors is $O_H (k^(d-2))$, including when $d=2$. This proves the profile lemma, even for strategies with arbitrarily many repetitions.

== The smaller row count

We now prove the lower estimates of §1. In a comparison through two terms, a strict increase in the first coefficient dominates any fixed second coefficient. The two copies of the whole block when $j=0$ give leading coefficient $2z$, so we exclude this case. For $j>0$ the larger part of height $H-j$ occurs with both complementary column pieces. Consequently
$ D >= 2 D_(H-j) (K). quad (3) $
For $2j<z$ this is strict at degree $d$. Assume $2j>=z$.

On mixed use (2) for $(H-j,j)$ at $K$. If $j>=a-1$, applying (1) twice and shifting one step gives at degree $d-1$
$ H-q-a H+2 C_2 (a)+2-z = W(a). quad (4) $
For $j>q$ in the exact range $z<=q+1$, §3 adds one.

When $1<=j<=a-2$, put $l=a-j$ and $r=z-a$. The expression in (4) now loses $C_2 (l)$, since $F_a (j)$ exceeds the linear expression (1) by this amount. We show how to recover the loss on the second test.

#br()
= 7. The second test after a small first cut

At $(H-j,j)$ let $u$ be the smaller part of the big block on the next test. Leaving it intact adds a pure term of degree $d$ with positive coefficient, since $z-j=l+r>=2$. For $u>0$, omit its $u$-row piece on mixed and count the other part separately on pure. This requires $2u>=l+r$ to avoid a strict increase at degree $d$, by adding the coefficients $z-u$ and $z-j-u$ when $2u<l+r$.

Write $f_t (x)=(x-1)t-F_t (x)$. It is nondecreasing in $x>=1$. Since $H-j-u>=q+1>=a-1$, the decrease of the potential at the big block is $a+f_a (u)$. A further split of $j$ can only help. After shifting the budget again the lower bound for the second coefficient is therefore
$ W(a) - C_2 (l) + f_a (u) - r. quad (5) $

Indeed $F_a (H-j)-F_a (H-j-u)=a u$ by (1). Subtract $F_a (u)$ and the shift $z=a+r$ to obtain the last two terms of (5).

We have $a>=2l+r$ from $2j>=z$. If $l=2$ and $u>=2$, then $f_a (u)>=a-2>=2+r$. If $l>=3$, put $p=ceil(l/2)>=2$. The function $f_t (p)$ increases by $p-1$ per unit of $t$ for $t>=p$. Thus
$ f_a (u)>=f_(2l) (p)+r. $
Direct summation gives
#tbl((auto,auto),
 [$l$],[$f_(2l) (p)-C_2 (l)$],
 [$2p$],[$(3p-1)(p-2)/2$],
 [$2p-1$],[$(p-1)(3p-4)/2$])
Both entries are nonnegative. Equality in (5) with the target $W(a)$ in the exact range requires $l=4$, $a=8$, $j=4$ in this last calculation. We deal with this tie and the remaining $u=1$ case next.

#br()
= 8. The boundary comparison

If $u=1$ then $l=2$, $r=0$, $z=a$ and $j=z-2$. The big block has $P+2$ rows. At budget $k-2$ omit the singleton from mixed and charge the pure block of $P+1$ rows. On the remaining mixed profile it suffices to use $(P+1,z-2)$ in the potential estimate, even if the second block divides. A division only reduces that potential.

The two contributions at budget $k-2$ are
#tbl((auto,auto,auto),
 [Heights], [Degree $d$], [Degree $d-1$],
 [$(P+1,z-2)$], [$z-1$], [$q-(z-1)P+2$],
 [$(P+1)$], [$1$], [$q+1-P$])
The first line follows from (1) with $t=z-1$. After subtracting $2z$ to change budgets we get
$ W(z)+q-z+1. $
This explains the possible loss of one at $z=q+2$. At $z<=q+1$ it is strict unless $z=q+1$. In the latter case $j=q-1$ and $2j>=z$ imply $q>=4$.

== Excluding an exact half of $z$

In the range $z<=q+1$, prove the root lower bound in increasing order of $z$ for this $P$. When $j=z/2$, (3) and the lower bound at $P+j$ show that the second coefficient is at least
$ 2 (W_"small" (j)-j) = 2(q+2-j(P+1)-j), $
where $W_"small"$ uses total $P+j$. This exceeds $W(z)$ by $q+2-z>=1$. The argument eliminates the possible tie at $z=8$, and also excludes $j=1$ for $z=2$. There is no half case when $z=1$.

This proves all lower bounds, including a strict second-order or leading-order gap for every first split outside the list in Theorem 2.

#br()
= 9. Building a strategy from star costs

A star has one row. At budget $v$ let
$ G_i (v)=sum_(2^r<i) C_r (v), quad L_m (v)=sum_(i=1)^m G_i (v) $
with $r>=0$. A list of $m$ stars with deficits $G_1 (v),...,G_m (v)$ is searchable. Indeed Pascal's identity gives
$ G_i (v)=G_i (v-1)+G_(ceil(i/2)) (v-1). $
Keep the first term on mixed and give the second to the pure answer. Put odd and even ranks on opposite sides. Each child then has its own initial list of ranks. At zero tests at most one possible pair remains. All these deficits are within capacity by the binomial theorem. Larger deficits work by restriction.

== A group of old blocks with an extra block

Suppose there are $Y$ old rows and $e$ extra rows in one further block, $Y+e<=P$. At budget $v>=d$, label all rows by distinct $d$-bit words. In each block divide its columns among all $P$ words. Run $d$ tests using corresponding row and column bits. At $t=v-d$ tests left, a surviving row specifies exactly one column word by subtraction. Different surviving rows give different words, so the survivors are disjoint stars.

Assign ranks $1,...,Y$ to the old rows. Give each old column word deficit $G_q (t)$, raised to $G_i (t)$ if larger on the complement of a row of rank $i$ in that block. Give every word of the extra block $G_P (t)$. On the all-ones history the extra rows fit after the old ranks. Any other history fixes at least one row bit, leaving at most $q$ rows, so the lower price suffices there. All words of one block are disjoint sets of columns. Hence we add their deficits to recover the deficit of the block.

Thus $n$ old blocks cost in total
$ n P G_q (t)+(Y-q)_+ C_(d-1) (t), quad (6) $
and $P G_P (t)$ suffices on the extra block. The same argument with $d+1$ bits works for $P+c$ rows alone, $1<=c<=P$, at cost $2P G_P (v-d-1)+c C_d (v-d-1)$.

#br()
= 10. Reserving enough for the pure replies

We will reduce the main mixed history to $H$ stars at budget $w=k-H+1$. We want every star to have a deficit of at least $P G_P (k)$, while keeping their sum exactly $L_H (w)$.

At each of $N$ steps on mixed put the stars in two groups of sizes $floor(H/2)$ and $ceil(H/2)$. On both pure replies use the initial list of star ranks at the next budget. End the mixed history with the initial list of $H$ ranks at $w-N$. Add the charges backwards using §2. Their sum is correct at each step since
$ L_H (v)-L_H (v-1) = L_(floor(H/2)) (v-1)+L_(ceil(H/2)) (v-1). $

Exactly $z$ pure ranks exceed $q$ at each step and all ranks there are at most $P$. Rotate all stars through the $H$ slots for $ceil(frac(2P,z))$ full rounds, so that
$ N=H ceil(frac(2P,z)). $
Each star collects at least $2P G_P (w-N)>=P G_P (k)$ for sufficiently large $k$. The last inequality follows already from $frac(G_P (w-N),G_P (k)) -> 1$. We may assign the terminal ranks in any order. In particular each rank above $P$ there contributes at least $C_d (w-N)$ to its assigned star.

== One designated star

In §13 we will keep one star in the last slot of the larger pure group throughout. Give it rank $H$ at the end. Its deficit at $w$ is exactly $G_H (w)$ by Pascal. Rotate the others through the remaining slots for $ceil(frac(2P,z-1))$ rounds of $H-1$ steps, with $z>=2$. Each again gets the required reserve. The designated star also has it for large $k$, since $G_H$ has degree $d$. In both versions $N<=2P H$.

The rotations are a finite part of the prefix. Once the ranks are canonical the strategy of §9 applies.

#br()
= 11. Choosing the cuts

First use the ordinary openings on page 2, excluding for now the extra $q-1$ case. For $z>q+1$ take $j=z-1$. Split into $j$ and $H-j$. Along the all-ones history thereafter divide a largest block into one row and all remaining rows of that block, until only stars remain. Break ties by row order. There is at most one old block with more than one row, and its height is at most $j$.

At step $s=2,...,H-1$, the current list has $s$ blocks. If the divided height is $h$, put $T=H-h$ and select the following number of old rows on the singleton side,
$ A_0=cases(min(q,T) & "if" z<=q+1, z-1 & "if" z>q+1). $
Put the old nonstar there if present, then fill with stars. This works because $T>=j$ and $A_0>=j$. The other old rows, numbering $B_0=T-A_0$, go with the $h-1$ rows. Both total heights on pure are at most $P$, since $A_0+1<=P$ and $B_0+h-1=H-1-A_0<=P$.

== Recovering column cuts

Start at the stars using §10. At each step backwards, the two new mixed blocks specify the two column deficits of the divided block, in opposite order. Every such piece contains at least one terminal reserve in its cost, so both extra blocks are covered by §9. For each old block, one deficit is already specified on mixed. Use the other one on its pure reply according to (6). The sum is the parent deficit.

At the first step each pure block of at most $P$ rows is covered by one reserve. If the larger side has $P+1$ rows, $j=z-1>=2$. Assign two final ranks above $P$ to descendants of those $j$ rows. Their combined leading coefficient two pays for the pure $P+1$ block of leading coefficient one. All comparisons concern sufficiently large $k$. Section 14 gives a uniform threshold.

#br()
= 12. The polynomial attained

Let $h_s$ be the height divided at step $s$ with $h_1=H$. Put $v_s=k-s-d$ and recall $b=min(z,q+1)$. The construction just given costs exactly
#result[
$ L_H (k-H+1) + sum_(s=2)^(H-1) ((s-1)P G_q (v_s) + (z-min(b,h_s)) C_(d-1) (v_s)). quad (7) $
]
Indeed (6) charges $s-1$ old blocks in total. When $z<=q+1$ the number of old ranks above $q$ is $(T-P)_+$. When $z>q+1$ it is $z-1-q+(q+1-h_s)_+$. Both give the coefficient in (7). No old block is charged in the first test.

The coefficient of $C_d (k)$ is $z$, from the terminal stars. Using Pascal to shift the arguments, the next coefficient is
$ H-q-z(H-1)+sum_(s=2)^(H-1) (z-min(b,h_s)) \
 = H-q-z - F_b (j)-F_b (H-j). $
Each of the two starting blocks gives one division at each height from its initial size down to two. Both initial sizes are at least $b-1$. By (1) the result is $W(b)$.

== Four examples

Here are the coefficients of (7) in increasing order, for $j=z-1$.
#tbl((auto,auto,auto,auto,auto,auto),
 [Rows],[$1$],[$k$],[$C_2$],[$C_3$],[$C_4$],
 [22],[594957],[$-61780$],[4020],[$-92$],[6],
 [23],[698654],[$-70270$],[4471],[$-109$],[7],
 [24],[814518],[$-79385$],[4935],[$-126$],[8],
 [25],[943626],[$-89165$],[5413],[$-143$],[9])

Only the last two coefficients are asserted to be optimal. This proves Theorem 1 and the upper estimate on page 2. To finish Theorem 2 we need one extra opening.

#br()
= 13. The additional opening at $H=3q+1$

Let $z=q+1$, $q>=4$. Split into $j=q-1$ and $P+2$. At step two detach a singleton $S$ from $P+2$. Put the $q-1$ old rows on its side. The other pure answer is $P+1$ alone. Formula (6) still applies on the singleton side, but the piece inherited from $S$ will need a separate check. Continue as in §11 from step three, with two conventions.

+ Use the designated star rotation of §10 for $S$. Assign three of the remaining $z-1=q$ final ranks above $P$ to descendants of the initial $q-1$ rows. They pay for the $P+2$ pure reply at the opening by §9.
+ When the old group $B$ has more than $q$ rows put $S$ last there. This is possible since $B$ contains only stars and the old nonstar on side $A$ has at most $q-1$ rows. When $B$ has at most $q$ rows, both old groups use only low ranks.

Consider the cost of $S$ at budget $v=k-2$ before paying for the pure $P+1$ block. It receives $G_H (k-H+1)$ at the terminal stars. This contributes one at degree $d$ and $1-(H-3)$ at degree $d-1$ in the basis at $v$. In subsequent divisions $B_0>q$ exactly at heights at most $q$. These heights occur $q-1$ times from the $P+1$ block and $q-2$ times from the $q-1$ block. By (6) the second coefficient of $S$ at $v$ is
$ 1-(H-3)+(q-1)+(q-2)=-q. $

Raise this deficit if necessary to the cost (7) for $P+1$ rows with $v$ tests. That polynomial has leading coefficient one and second coefficient $1-q$. The difference is eventually positive. The increase is one at degree $d-1$ and zero at degree $d$. Restricting the mixed strategy to fewer columns is legitimate. The new value covers the outstanding pure answer.

Before the increase the calculation of §12 gives $W(z)-1$, since $j=z-2$ loses $C_2 (2)$ in (1). The increase restores $W(z)$ and proves Theorem 2.

#br()
= 14. Widths and a sufficient budget

The ordinary constructions are valid for $k>=16H^4$. The same threshold suffices for the extra opening, with the increase in §13 taken as the positive part of the polynomial difference. The assertion about its two leading coefficients is asymptotic.

Here are details of the size checks. All prefixes stop at lists with canonical star costs or at restrictions of such lists. A branch uses at most $4H^2$ prescribed steps before that point. Indeed the main path has $H-1$ divisions and at most $2P H$ rotations. A pure answer instead uses at most $d+1$ labelling steps, except for the special $P+1$ answer at depth two. That answer uses the ordinary construction with $k-2>=16(P+1)^4$.

For $i<=d$ and $0<=s<=4H^2$, the product formula gives
$ frac(C_i (k-s),C_i (k)) >= 1 - (i s)/(k-i+1) >= 3/4. $
This proves the reserves in §10, including the designated star, since
$ 2P G_P (k) <= (2P d^2)/(k-d+1) C_d (k)<1/4 C_d (k). $
At the opening, two reserved high ranks give at least $3/2 C_d (k)$, covering $P+1$ rows. Three give $9/4 C_d (k)$, covering $P+2$. Both comparisons use the last cost in §9.

The terminal star sum and all old charges involve at most $H+P sum_(s=2)^(H-1) (s-1)<=H^3$ rank costs. The increase at §13 costs at most another such sum. Hence every initial or inherited deficit is at most
$ 2H^3 (d+1) k^d <= k^(d+4) <= 2^(k/2) <= 2^(k-4H^2). $
Use $log_2 k<=sqrt(k)$ and $d+4<=2H$. This bound covers each specified column piece. Thus widths can be chosen as ordinary nonnegative integers. A pure strategy needing a smaller deficit is restricted to the columns supplied.

#br()
= 15. Checking the construction

No computation is needed for the general theorems. The following commands use Python 3.9 or later with the standard library.

#raw("python3 -B frontier.py 22 400\npython3 -B frontier.py 25 20000 --opening 7 --path\npython3 -B audit.py\npython3 -B audit.py --profiles 25",block:true)

#raw("frontier.py") reconstructs all charges on the main mixed history. It sets the star ranks, sums the rotation costs, assigns old group ranks and recovers each pair of column pieces backwards. It then compares the root sum to the polynomial computation. With #raw("--path"), row intervals start at zero and exclude the right endpoint. At step $s$ the two column counts are $2^(k-s)$ minus the printed deficits.

#tbl((auto,auto,auto,auto,auto),
 [Rows],[Tests],[$j$],[Root deficit],[Selected deficit],
 [22],[400],[5],[5627132757],[3869909891],
 [25],[400],[8],[8339981726],[4651230070],
 [25],[20000],[7],[59792766598968322],[13945040706647549])

These examples pass direct capacity and reserve checks, which can work below the sufficient threshold of §14.

#raw("audit.py") checks the two-term inequalities on lists of row counts, enumerating row cuts up to permutations of identical blocks. Through 25 rows this covers 9,284 profiles and 16,634,622 cuts. It also checks the opening comparisons through 160 rows, and takes finite differences of the construction costs to recover their binomial coefficients.

== Background

The question and binary labels are from Fedor Karpelevitch, #link(fixed+"#page=8")[_Quantitative group testing with a fixed shore_, §5.2 and Supplement S5]. The accounting and rotations build on #link(gh+"49be93ea1c716b32fb2e488d2e740150f4ced324/certificates/FiveAbove/Proof.pdf")[_Five rows above a power of two_]. The present argument uses neither its lower bounds nor a converse theorem for star forests.

