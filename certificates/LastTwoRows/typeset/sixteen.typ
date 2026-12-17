#import "style.typ": body, result, teal, muted, ink, rule
#let src = "https://arxiv.org/pdf/2611.09076v2"
#let ask = src+"#page=8"
#let inputs = src+"#page=7"
#let star = "https://arxiv.org/pdf/2609.38284v2#page=2"
#let public = "https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2787206"
#show: body.with(title:"Two terms for fifteen and sixteen fixed rows",number:"2611.09076",running:"Fifteen and sixteen rows",field:"Quantitative group testing",source:ask,written:public)
#set text(size:14.0pt)
#set par(leading:.65em,spacing:.88em)
#show math.equation.where(block:true): set block(above:.5em,below:.5em)
#show raw: set text(size:10.8pt)
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:(x,y)=>if y==0 {(bottom:rule+.8pt)} else {none},inset:(x:8pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))

= Two terms for fifteen and sixteen rows

Two disjoint sets contain one defective item each. A query chooses any subset of all the items and receives the number of defectives in it. Write $n(k,H)$ for the largest size of the second set when the first has size $H$ and both defectives must be identified in at most $k$ adaptive queries. Call the two sets rows and columns. Put $C_i(k)=binom(k,i)$.

#result[
*Theorem.* As $k$ tends to infinity,
$ 2^k-n(k,15) &= 7 C_3(k)-52 C_2(k)+O(k), \
  2^k-n(k,16) &= 8 C_3(k)-58 C_2(k)+O(k). $
For fifteen rows the unique first row division attaining both coefficients, up to exchange, is $10+5$. For sixteen it is $10+6$. Each result can be attained to the displayed precision with a fixed finite pattern of row cuts.
]

#link(ask)[Karpelevitch, §5.2], asks for lower terms and for finite patterns attaining the exact optima. The leading term follows from his fixed-shore theorem. Here we determine the quadratic coefficients for these two cases. Determining the remaining linear and bounded terms would require more information.

== The shared piece

If a test separates one row from a block of ten, one of the column pieces must work both with that single row and with the other nine. The nine rows impose a cubic loss even though the single row alone would allow a full binary search. We retain both the total loss and the loss on the list with some of these single rows removed.

The proof uses a finite calculation on at most sixteen rows. Sections 1–6 specify every comparison. Sections 7–10 give the two constructions. The last section describes the accompanying integer and rational checker.

#pagebreak()
= 1. Counting the losses

A state is a list of disjoint complete bipartite graphs, called blocks. The unknown pair is one edge. At remaining budget $v$, a block with $t$ rows and $w$ columns has deficit $2^v-w$. Fixing one row leaves only two answers at each test, so the deficit is nonnegative. We allow empty widths and retain their rows. Write $h$ for the list of row counts, $H$ for its sum, $s$ for its length and $D$ for the sum of the deficits.

A test on one block selects $x$ of its rows and leaves $y=t-x$ unselected. The selected and unselected columns have deficits $a,b$ at budget $u=v-1$. They sum to the old deficit. Each piece occurs with at least one row on some outcome, so both deficits must be nonnegative. At zero rows omit the entry.

#tbl(3,[Answer],[Name],[Rows and column deficits],
[$2$],[First pure],[$(x,a)$],
[$1$],[Mixed],[$(x,b), (y,a)$],
[$0$],[Second pure],[$(y,b)$])

If both $x,y$ are positive the block splits. Otherwise call the block old at this cut. Form $m$ from all mixed entries and $A,B$ from only the old entries of the two pure answers. Then
$ D=D_m+D_A+D_B. $
For a split block we can delete the $y$ entry from $m$ and include the $x$ entry on the first pure answer instead. The two have identical columns. We may exchange $x$ and $y$ in this rule.

== Two inputs

Write $L_j(v)=sum_(i>=0)(j-2^i)_+ C_i(v)$. By #link(inputs)[Karpelevitch, Lemma 3], $D>=L_H(v-H+s)$ for $v>=H-s$. His §5.1 gives a searchable assignment on any fixed profile with at most eight rows and total deficit $(H-4)_+ C_2(v)+O(v)$. For one or two rows use losses zero and one.

#pagebreak()
= 2. Profiles with at most eight rows

For comparing lower bounds, a pair $(r,b)$ at budget $v$ means
$ D>=r C_3(v)+b C_2(v)-O(v+1). $
Pairs add and can be compared in lexicographic order. A pair calculated at $v-1$ becomes $(r,b-r)$ at $v$. For a list $h$ with $H<=8$, use $(0,(H-4)_+)$. We need one further coefficient when a cut leaves all rows together in their respective blocks. Call such a cut a wait.

#result[
For $4<=H<=8$, put $l=H-4$ and
$ e(h)=H-2-sum_(t in h) sum_(i=2)^t min(l,i). $
Then $D>=l C_2(v)+e(h)v-O(1)$.
]

For $H=4$ the input of §1 suffices. For $H=2,3,4$ the same input gives, eventually,
$ D>=(H-2)v+H-1-(H-2)(H-s). $
In particular a two-row list costs at least one.

For $H>4$ induct on $H-s$. A list of single rows, called stars, satisfies the result by $L_H$. At a split let $F(t)=sum_(i=2)^t min(l,i)$. The difference $F(t)-F(x)-F(y)$ for $x+y=t$ with positive parts is least at $x=1$ or $y=1$, by monotonicity of successive differences. It is at least $min(l,t)$.

If $S$ rows are in splitting blocks, the mixed induction thus gains at least $min(l,S)$ at degree one. The old pure lists pay at least $(l-S)_+$ at that degree. Indeed they have $H-S$ rows between them, and a list with $a$ rows pays at least $(a-2)_+$ in units of $v$, or a positive quadratic term. Together they pay the $l$ needed to lower the mixed budget by one.

#pagebreak()
= 3. A finite bound for larger profiles

To finish §2 at a wait, the mixed profile is unchanged. The pure totals must both be in $[2,4]$ or their costs strictly exceed the needed leading difference. In that interval write the two totals as $2+l_i$, so $l_1+l_2=l$. The two eventual estimates of §2 supply $l u$ and a constant of at least
$ H-2-sum_(i=1)^2 sum_(t in h_i) l_i(t-1) >= e(h), $
since $l_i<=2$ and $l_i<=l$. This covers $l C_2(v)+e(h)v$ minus its value at $u=v-1$. Sum through all waits until a split or a bounded budget. The possible bounded loss at that endpoint is absorbed in $O(1)$.

== A recursion for $9<=H<=16$

Let $r(h)=(H-8)_+$. We compute a valid pair $(r(h),b(h))$. Use §2 for smaller totals, with the empty list costing zero. For all stars set $b(h)=H-4$ by $L_H$. Otherwise take the minimum of the following offered numbers over every cut of every block’s rows.

+ *A split.* Add the pairs for $(m,A,B)$ from §1. Also try each single exchange of a shared piece as in §1. Choose the largest sum $(q,d)$ lexicographically. The ordinary sum already has $q>=r(h)$. If $q=r(h)$ offer $d-q$. Otherwise this cut costs strictly more at leading order.
+ *A wait.* If both pure totals lie in $[4,8]$, offer $e(A)+e(B)$. In other cases the pure costs have a cubic term or exceed $r(h)$ at degree two.

The split rule uses only smaller profiles in order of $(H,H-s)$. At a wait the pure contributions cover $r(h) C_2(u)+b(h)u-O(1)$, the needed difference up to bounded error. A chain of waits costs at most $O(v)$ in errors. This proves the recursion, including waits of unbounded length. The program checks that the minimum exists in every evaluation.

#pagebreak()
= 4. The possible first divisions

At the root let $y$ be the smaller part and $x=H-y$. If $y<=3$, both pieces of the column set are used with $x$ rows, on different answers. They cost at least $2(x-8)>H-8$ at degree three, also when $y=0$. Otherwise apply §3 on the mixed list $(x,y)$ at budget $k-1$. The following entries are $b((x,y))-(H-8)$, expressed in the original budget $k$.

#tbl(6,[$H$],[$y=4$],[$y=5$],[$y=6$],[$y=7$],[$y=8$],
[15],[$-51$],[$-54$],[$-50$],[$-48$],[—],
[16],[$-59$],[$-56$],[$-60$],[$-57$],[$-56$])

We need to improve three of the entries. For $(10,5)$ and $(10,6)$ it suffices to prove the pairs $(7,-45)$ and $(8,-50)$ at budget $k-1$. The other case, $(12,4)$, needs $(8,-49)$ there to exclude that opening from equality.

== The four and the two

For $(12,4)$, the rule in §3 already gives $(8,-49)$ or better on every cut except one, up to exchange. The twelve divide as ten and two, with the old four on the pure side of the two. A wait would leave at least twelve rows in a pure list. Write $T$ for the root loss and $D$ for the loss on the next mixed list $(10,4,2)$ at $k-2$. Then $T>=D$.

Delete the four and two from that list, leaving loss $D'$ on the ten. Write $p$ for the initial deficit with the four after the opening and $q$ for that with the new two. By the column accounting
$ T=D'+p+q. $
The columns for $p$ occur with twelve pure rows at $k-1$ and those for $q$ with ten at $k-2$. The recursion gives $b((12))=-30$ and $b((10))=-12$, so their respective pairs at $k$ are $(4,-34)$ and $(2,-16)$.

#pagebreak()
= 5. Two simultaneous inequalities

Mark some blocks. Use $D'$ for the loss on the list $h'$ after deleting them, and write $r=r(h)$ and $p=r(h')$. For integer targets $f,g$ the assertion at this state is the following disjunction, with both pairs at its own budget.
#result[
$ D >= (r,f) quad "or" quad D+D' >= (r+p,g). $
]
Here and below the comparison with a pair includes the linear error of §2. The starting states are

#tbl(5,[List],[Marked sizes],[$r,p$],[$f$],[$g$],
[$(10,5)$],[none],[$7,7$],[$-45$],[$-90$],
[$(10,6)$],[none],[$8,8$],[$-50$],[$-100$],
[$(10,4,2)$],[$4,2$],[$8,2$],[$-41$],[$-44$])

For the first two states $D'=D$. The third state occurs at $k-2$. Its first alternative gives $T>=(8,-57)$ at $k$. In its second alternative §4 gives
$ 2T >= D+D'+p_"col"+q_"col" >= (10,-64)+(4,-34)+(2,-16)=(16,-114), $
where the last two terms use the column deficits of §4. This too gives $(8,-57)$ at $k$, as required.

== When to stop

If $b(h)>=f$ or $b(h)+b(h')>=g$, stop by §3. Otherwise enumerate the row cuts. Within each class of equal block sizes and identical marks it suffices to try the selected row counts in nondecreasing order. Testing both pure orientations avoids any further symmetry convention.

At any test with a split, the strongest sum from §3 already proves the first alternative if it gives a larger cubic coefficient or the same cubic coefficient and a shifted second coefficient at least $f$. For the cuts left over the old totals are at most eight. The next page describes how to carry the two alternatives through the cut.

#pagebreak()
= 6. How a mark enters the count

All mixed pieces inherit their parent’s mark. There is one additional rule. Suppose an unmarked block of $t>=6$ rows splits as $t-1$ and one. Let $U$ be the old list on the pure answer with the $t-1$. If its total $i$ equals $10-t$, mark the new mixed singleton. At most one such event occurs in any cut reached below, as checked by the finite loop.

The singleton’s columns occur with the $t-1$ pure rows. Together with $U$ these give nine rows. Put $c=b((t-1)+U)$, where $+$ denotes list concatenation. To bound $D+D'$, use the new marked singleton only in the full mixed list. Charge the missing copy instead by applying $(1,c)$ to this pure nine. This uses the old columns of $U$ at most once. Both $U$ and its residual sublist have at most four rows, so replacing their ordinary estimates of zero in this count costs nothing. All other old pure pieces retain their ordinary charges. Without a new mark use $c=0$.

Write $m'$ for the residual mixed list. A new mark decreases the residual total by one. Thus $r(m')$ plus the number of new marks is at least $p$. If it is greater, the combined alternative already holds at leading order. Otherwise put
$ a=b(A)+b(B), quad a'=b(A')+b(B')+c. $
Recur on the marked mixed child with targets
$ f_"next"=f+r-a, quad g_"next"=g+r+p-a-a'. $
If either alternative holds there, §1 and Pascal’s identity give the corresponding alternative here.

== Waits

For a wait, test each of the two alternatives separately. For the first, require $e(A)+e(B)>=f$ if both totals are in $[4,8]$. For the second, add the analogous sum for $A',B'$ and require at least $g$. In the second comparison a total outside that interval in either pair suffices by strict leading gain. Every residual total at a continuing state is at least eight.

#pagebreak()
= The finite verification

A split increases the number of mixed blocks while preserving their total row count. Thus we can induct on the number of rows in excess of the number of blocks. At any fixed state, pass through the initial run of waits until a split or a bounded budget is reached. The state, including the targets and marks, does not change in a wait. Both alternatives have their required differences covered, up to $O(1)$ per wait. Starting at the endpoint we can use whichever alternative holds there, with $O(v+1)$ error after summing back. The number of states and the number of split levels are bounded independently of $v$.

The following is the finite check of §§4–6. Memoize a state by its sorted marked list and both targets. Count it only when neither ordinary estimate of §5 finishes the comparison. The cuts column includes the waits. The column labeled “Direct” counts splits finished by the full bound before considering a new mark.

#tbl(6,[Start],[States],[Cuts],[Waits],[Direct],[New marks],
[$(10,5)$],[6],[1,044],[80],[944],[12],
[$(10,6)$],[6],[1,218],[80],[1,118],[12],
[$(10,4,2)$],[13],[5,403],[404],[4,867],[66])

All waits pass both comparisons. For the third start 28 cuts close by a strict leading gain in the combined count. Every other continuation terminates by a profile estimate, a direct split bound or a proved state. No unresolved all-star state occurs. This proves all three starting assertions. The standard-library program on the last page reproduces the calculation.

#result[
*Conclusion for the lower bounds.* At fifteen rows the second coefficient is bounded below by $-52$ for the opening $10+5$ and by $-51$ for every other opening with optimal leading term. At sixteen the analogous bounds are $-58$ for $10+6$ and $-57$ for every other opening. It remains to attain the better value in each case.
]

#pagebreak()
= 7. Building searchable lists

We describe strategies at sufficiently large budgets. The number of rows and the number of prescribed levels are fixed. Hence polynomial deficits fit within the binary capacities. Increasing a deficit deletes columns and preserves searchability.

*Stars.* By #link(star)[Karpelevitch’s Theorem 1.2], for a fixed number of stars the eventual condition is that every subset of $j$ stars have total deficit at least $L_j(v)$. Put
$ G_j(v)=L_j(v)-L_(j-1)(v)=sum_(i:2^i<j) C_i(v). $
For $9<=j<=16$ this is $C_3(v)+C_2(v)+O(v)$.

*Adding one star.* To a searchable list of $j-1$ rows one can add a star with deficit $G_j(v)$. For $j=1$ use binary search. Otherwise put its row with the smaller pure group of the first query. The group has at most $floor((j-1)/2)$ rows. Give the new star deficit $G_j(v-1)$ on mixed and $G_(ceil(j/2))(v-1)$ on that pure answer. These sum to $G_j(v)$ by Pascal. The claim follows by induction, since the required amount on each child is monotone in the number of rows there. At zero tests the added star is empty for $j>=2$.

*Adding several rows.* For a new block of $a$ rows use $l=ceil(log_2 a)$ queries of the old strategy to read distinct binary row labels and halve the new columns each time. An early stop in the old strategy can be padded. On each history, subtracting a fixed row’s bits determines its column bits. Different rows require different column strings, so surviving new pairs form disjoint stars. When the combined total $j<=8$, a deficit $2^l G_j(v-l)=O(v^2)$ for the block suffices by the star rule. We can assume a multiple of $2^l$ for the width and then restrict.

Consequently, on an old list of $s<=8$ rows we can assign one unit of $C_2(v)$ to each of any prescribed $(s-4)_+$ or fewer stars, keeping the optimal leading total of $(s-4)_+$ units. Start with §1 on the other rows and append the prescribed stars last.

#pagebreak()
= 8. The pure answer with nine rows

The cuts in the construction repeatedly separate one row from a larger block. Call this a peel. In a peel of $t$ let $U$ count the old stars on the pure side with $t-1$ rows. The other pure side has $V$ old rows and the singleton. We use $t-1+U<=9$ and $1+V<=8$. At equality in the first condition, mark the mixed singleton.

#result[
For $0<=i<=4$, a list $(9-i,1^i)$ at budget $v$ can be searched with the old $i$ stars costing just $O(v)$ and the large block costing
$ C_3(v)+(i-3)C_2(v)+O(v). $
]

Peel the large block down to single rows, a total of $8-i$ tests. In a peel put up to four old stars with the singleton, taking as many as possible. Place the others with the remaining block. Each old list has at most four rows and costs $O(v)$, and each pure answer including its new block has at most eight rows.

At the end the budget is $w=v-8+i$. Give each old star deficit $G_4(w)=O(w+1)$ and share the balance of $L_9(w)$ as equally as possible among the new stars. Every proper subset containing a new star has a positive cubic term and at most eight rows. Subsets of old stars satisfy the prefix condition by monotonicity of $G$. Rounding to integers while keeping the total fixed is harmless.

Now reconstruct the mixed history backwards. An old block needs the sum of its pure and mixed deficits. A splitting block needs the sum of its two mixed deficits, and those same column pieces must also work on the respective opposite pure answers. Both pieces contain a new terminal descendant, so each has a positive cubic share and covers the cost of adding the required block by §7. The total loss is $L_9(w)+O(v)$. Since $L_9(w)=C_3(w)+5 C_2(w)+O(w)$, shifting back gives the stated coefficient.

#pagebreak()
= 9. The initial cuts

First divide the rows as $X+Y=10+(H-10)$. Follow the mixed answers. The entries below specify peels. The column $u$ lists the marked stars among the $U$ old stars, and “New” names a mark created at this step. All remaining old rows go with the singleton. The depth $d$ includes the opening. The last column lists old stars given one quadratic unit each at this step.

#let head=([Depth],[Peel],[$U$],[$u$],[$V$],[New],[Paid])
#text(weight:"bold",fill:teal)[Fifteen rows]
#tbl(7,..head,
[2],[$X:10$],[0],[—],[5],[$A$],[—],
[3],[$X:9$],[1],[$A$],[5],[$B$],[—],
[4],[$X:8$],[1],[$A$],[6],[—],[$B$],
[5],[$X:7$],[2],[$A$],[6],[—],[$B$],
[6],[$Y:5$],[4],[$A B$],[6],[—],[—],
[7],[$X:6$],[4],[$B$],[5],[$C$],[$A$])

#text(weight:"bold",fill:teal)[Sixteen rows]
#tbl(7,..head,
[2],[$X:10$],[0],[—],[6],[$A$],[—],
[3],[$X:9$],[1],[$A$],[6],[$B$],[—],
[4],[$X:8$],[1],[$B$],[7],[—],[$A$],
[5],[$Y:6$],[3],[$A B$],[7],[—],[—],
[6],[$Y:5$],[4],[$A B$],[7],[—],[—],
[7],[$X:7$],[3],[—],[6],[$C$],[$A B$],
[8],[$X:6$],[4],[$C$],[6],[$D$],[$A B$])

By §7 the old lists cost $(U-4)_++(V-4)_+$ quadratic units. Each listed payment fits on its own side. At each new mark §8 supplies the nine-row answer with $i=U$, using $O(k)$ on its old stars. The columns shared with the new mark must pay one cubic unit and $U-3-d$ quadratic units in the original budget $k$.

#pagebreak()
= 10. Finishing the construction

Both tables leave blocks of sizes five and four. Peel $X$ at five, then $X,Y$ at four, $X,Y$ at three and $X,Y$ at two. At each peel take $U=9-t$ stars, including just $B$ among the marked stars for fifteen rows and just $A$ for sixteen. The other old side has $V=H-9$ rows. At five give one unit to every mark on the $V$ side. At the next six peels give one unit to every mark. The $U$ side now has at least five rows, so all these payments fit. Newly separated pieces in this part need no marks.

The final budget is $w=k-(H-1)$. There are twelve unmarked stars. Distribute $L_12(w)$ among them with leading coefficient $1/2$ for each of the $H-10$ descendants of $Y$ and either $3/14$ for each of the seven remaining stars at fifteen or $1/6$ for each of the six at sixteen. The coefficients sum to four. Each lies strictly between zero and one. Thus a nonempty proper subset of size $j$ has coefficient strictly above $(j-8)_+$, by also considering its complement. Rounding with fixed total preserves searchability for large $k$.

Append the marked stars last. Each pays $G_j(w)$ for some $13<=j<=H$, contributing one cubic and $2-H$ quadratic units in budget $k$. Here are the remaining checks, in alphabetical order of marks.

#tbl(4,[Rows],[Required],[Paid later],[Final plus later],
[15],[$-5,-5,-6$],[$8,8,7$],[$-5,-5,-6$],
[16],[$-5,-5,-7,-7$],[$9,9,7,7$],[$-5,-5,-7,-7$])

Increase terminal deficits by $O(k)$ if necessary for the lower terms at the finitely many equalities. Every other shared piece in a peel has positive cubic share and suffices by §7. At the opening, descendants of $Y$ have total cubic share $(H-10)/2>2$, enough for the pure ten by #link(ask)[the fixed-shore leading term]. Descendants of $X$ more than suffice for the other pure answer.

#pagebreak()
= Totals and verification

The old pure lists have quadratic cost 9 for the first table of §9 and 17 for the second. The seven final peels add 26 and 33 respectively. Let $J$ denote the combined cost. Reconstruction counts every terminal loss once and adds precisely the old pure losses. Hence the total is
$ L_H(k-H+1)+J C_2(k)+O(k). $
The two quadratic coefficients are
$ 15-4-14 dot 7+35&=-52, \
  16-4-15 dot 8+50&=-58. $
Together with the lower bounds, this proves the theorem. $square$

All the auxiliary constructions use a fixed number of prescribed tests before star forests. In §7 one may extend a shorter branch by extra row cuts, using the star rule on surviving single rows. The leading-term construction of #link(inputs)[Karpelevitch, §5.1], likewise uses a bounded number of row-bit queries. The choices of integer widths can depend on $k$.

== Reproducing the comparison

From the folder containing the proof files run

#raw("python3 -B searches/lasttwo.py")

Only the Python standard library is required. The program uses integers and exact fractions, without an optimization solver.

+ #raw("bound") implements the recursion of §3. #raw("opening") checks the two opening arrays and finds both orientations of the exceptional second cut.
+ #raw("certify") tests the two alternatives on a common history. A failed wait inequality, a second simultaneous new mark or an unresolved all-star state aborts the calculation.
+ #raw("construction") checks the assignments, the size of each old list, all possible counts of the two kinds of unmarked stars in a subset, every marked payment and the final coefficients. This part does not call the lower-bound routines.

The analytic inputs are #link(src)[F. Karpelevitch, _Quantitative group testing with a fixed shore_], Lemma 3 and §5.1, and #link(star)[his star-forest sufficiency theorem], Theorem 1.2.

