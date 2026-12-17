#import "style.typ": body, result, teal, muted, ink, rule
#let paper = "https://arxiv.org/pdf/2609.38284v2"
#let ask = paper + "#page=18"
#let desk = "https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2769209"
#show: body.with(title:"The nine-test boundary for star forests", number:"2609.38284", running:"Sixty-two stars in nine tests", field:"Quantitative group testing",source:ask,written:desk)
#set text(size:14.8pt)
#set par(leading:.72em,spacing:.92em)
#show raw: set text(size:11pt)
#show math.equation.where(block:true): set block(above:.52em,below:.52em)
#let blk(t) = block(fill:rgb("#f3f6f7"),inset:(x:10pt,y:8pt),width:100%)[#t]
#let tbl(columns,..items) = {
  set text(size:13pt)
  set par(justify:false)
  table(columns:columns,align:center+horizon,inset:(x:9pt,y:6.5pt),
    fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
    stroke:none, ..items)
}
= The exceptional budget

A hidden edge belongs to a disjoint union of stars. Each test selects a set of vertices and reports how many endpoints of the edge are in the set. We may use earlier answers to choose the next test.

Let $B(k)$ be the greatest support size through which Aigner’s necessary prefix bounds always guarantee a successful search with $k$ tests. In #link(ask)[§6 of his paper], Fedor Karpelevitch gave the interval $33<=B(9)<=62$. His negative example has 63 stars.

#result[
*Theorem.* $B(9)=62$. For every list of at most 62 star widths satisfying the nine-test prefix bounds, one of the three schedules on page 4 works. The search may be completed using the known results at five, seven and eight tests.
]

The main difficulty is that the schedules need not work on all real lists allowed by the inequalities. We use flow calculations to isolate the ways each schedule can fail. The first schedule has just two possible obstructing sets. A different schedule covers each of them.

One joint obstruction survives the linear argument. It disappears for integer widths by a short calculation with 17 possible prefix lengths. This last step is essential to the certificate.

The #link(desk)[submitted proof and standalone checker] contain all the data. The manuscript below explains the finite checks and gives a second way to check the integer calculation by hand.

#pagebreak()
= The necessary bound and its sharpness

Number the labels from zero, with widths $x_i$ in decreasing order, allowing ties. Write
$ H_k(s)=sum_(j=0)^k binom(k,j) min(s,2^j), quad H=H_9. $
A list is majorized at budget $k$ when the first $s$ entries sum to at most $H_k(s)$ for every $s$.

For a fixed star, its centre decides which pure answer, 0 or 2, is possible in a given test. The other possible answer is the mixed answer 1. Prescribing the $j$ pure positions in a transcript therefore allows at most one word for each fixed star and at most $2^j$ words in total. Distinct edges must give distinct words. This proves the bound by summing over the choices of positions.

== The 63-star obstruction

Here is Karpelevitch’s #link(paper+"#page=24")[Appendix A.6] example, with multiplicities in the second row.

#align(center)[#tbl((1.5fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),
 [Width],[512],[511],[502],[466],[382],[256],[134],[133],
 [Count],[1],[1],[2],[4],[8],[15],[30],[2],
)]

The first 31 widths are the successive increments of $H$. The final 32 balance the remaining canonical sum $256+31 dot 130=4286$ as evenly as possible. Thus majorization holds with equality at 31 and 63.

With $s$ stars and $a$ of their centres selected, the first test allows at most $H_8(s)+H_8(a)+H_8(s-a)$ edges. The mixed child accounts for the first term and the two pure children for the rest. The identity
$ H_9(s)=H_8(s)+H_8(floor(s/2))+H_8(ceil(s/2)) $
follows termwise from Pascal’s recurrence.

#pagebreak()
= Why the obstruction fails

At a tight prefix the first test must attain the maximum in the preceding bound. In the first 31 stars the colour counts must be 15 and 16. In the entire list they must be 31 and 32. Indeed, the increments of $H_8$ decrease strictly across the boundaries 16 and 32, so moving one more step away from these balanced splits loses capacity.

Each of the three children must attain its own bound, on the full set and on the 31-star head. In particular every star must have at least
$ H_8(63)-H_8(62)=37 $
edges in the mixed child. Otherwise removing that label violates the bound on the other 62.

The colour with 15 head stars receives either 16 or 17 tail stars. Each can supply at most $134-37=97$ pure edges. In the two cases the required totals are
$ H_8(31)-H_8(15)=1558>16 dot 97, $
$ H_8(32)-H_8(15)=1651>17 dot 97. $
Both are impossible. Thus $B(9)<=62$.

== The positive problem

For the rest of the argument pad the list with zeros to exactly 62 labels and assume all the prefix inequalities. Set $U={0,1,...,61}$. For $S subset.eq U$ abbreviate the total of the widths in $S$ to $x(S)$.

We give a finite choice of schedules on these same ordered labels. Padding causes no difficulty. Discard the dummy stars in the resulting search, since no possible hidden edge uses one.

#pagebreak()
= Three schedules on the same labels

In row $s$ of the following display, the five hexadecimal masks are $A,B,C,F,D$ in that order. Bit $i$, starting with the low bit, determines the colour of centre $i$. Ignore the top two bits.

#blk[
#raw("1   214fa71dbaa82baa 54b31be29aaad1c6 0f0a574fc22fb236"+"\n"+"    8db90ce96393ac53 e826cd2b3a99b139"+"\n\n"+"2   4640bcbffca017c5 65b2b9926da4c936 91db03a7b346a365"+"\n"+"    18d39d59e1ac2ec9 4535e467c85e5656"+"\n\n"+"3   ef151d225497e836 8162f69d55962e65 c2a9e8d9664d2ec6"+"\n"+"    5b90ce8e84fce29c 95e033e3d2954e99")
]

Test centres of colour 1. On successive mixed replies use A, B, C and D. Stop the schedule after a pure reply, except that a pure C is followed by F and then the schedule stops. Stop after D regardless of the reply. The unused budget is available for a finishing search.

In the table, a letter denotes the partition into its two colours. CF denotes their common refinement. Each cell is a separate terminal history. Here $d$ counts pure replies and $r$ counts tests remaining.

#align(center)[#tbl((2.35fr,.75fr,.75fr,1.75fr),
 [Partition], [$d$], [$r$], [Number of cells],
 [A], [1], [8], [2],
 [B], [1], [7], [2],
 [C, D], [1], [5], [4],
 [CF], [2], [5], [4],
 [All labels], [0], [5], [1],
)]

All A cells have at most 32 labels and all B cells at most 31. By #link(paper+"#page=2")[Theorems 1.1 and 1.3], each terminal admits a finishing search if its assigned widths are majorized at the remaining budget.

#pagebreak()
= An exact allocation test

For each terminal cell $I$ with parameters $r,d$, use $r+1$ layers, one for each $0<=j<=r$. Write
$ h=2^(d+j), quad t=2^j, quad w=binom(r,j). $
The layer has capacity $w$ for each label of $I$ and total capacity $t w$. For schedule $s$ put
$ F_s(S)=sum_"layers" w min(t,|I ∩ S|). $

#result[
If $x(S)<=F_s(S)$ for every $S subset.eq U$, the schedule succeeds.
]

Join a source to the labels with capacities $x_i$, each label to its incident layers with capacities $w$, and each layer to the sink with capacity $t w$. The cheapest cut with source-side labels $S$ costs $x(U without S)+F_s(S)$, by independently choosing the side of each layer. Thus there is a flow of value $x(U)$, and it may be chosen integral.

Route that many distinct leaves to the terminal of each layer. On any set of $u$ labels in a terminal the assigned total is bounded by $sum_(j=0)^r binom(r,j) min(u,2^j)=H_r(u)$. The cited terminal results apply.

== The actual tests

At each node a leaf assigned to a pure child goes on the same side of the test as its centre. A leaf assigned to the mixed child goes on the opposite side. The masks ensure that the pure answer is the one belonging to that leaf’s assigned path. Disjointness of the stars lets us implement all these choices in a single test at that node.

Call $S$ a failed cut for schedule $s$ if $x(S)>=F_s(S)+1$. The unit on the right uses integrality of the widths and of all layer capacities.

#pagebreak()
= A sharp bound for one or two sets

The $i$th canonical width is $g_i=H(i+1)-H(i)$. By #link(paper+"#page=6")[§2.5 and Lemma 2.3], every ordered majorized list is dominated by a convex combination of lists obtained by partitioning $g$ into consecutive blocks and replacing each block by its average. Here are the reasons in brief.

Increase the list to one of maximum total under the same inequalities and ordering. If the total is short, increase the first entry after the last tight prefix. A tie across that prefix would force the next prefix to be tight as well, by concavity of $H$. Thus such an increase is possible.

On the resulting full-total polytope, consecutive tight prefix indices delimit blocks. At a vertex the entries between them must be equal. Otherwise perturb two distinct constant runs oppositely while preserving their sum. All intermediate prefix constraints are strict, and a tie across a tight boundary would again force a neighboring tight prefix. This proves the description.

== The function #raw("mx")

Take $v$ equal to the indicator of $S$ or the sum of the indicators of $S$ and $T$. Put $V_b=sum_(i<b)v_i$. The largest weighted total over block averages is given by $M_0=0$ and
$ M_b=max_(0<=a<b) (M_a+(H(b)-H(a))(V_b-V_a)/(b-a)). $
This conditions on the last block. Return $floor(M_62)$, since the original weighted total is integral. The checker multiplies through by the least common multiple of 1 through 62 and floors only once, after the final maximization.

This gives a sharp real bound followed by an integer rounding. We shall need a stronger integer bound on just one set.

#pagebreak()
= Which cuts could possibly fail?

For each step location $h=2^j$, the layers at $h$ supply $binom(9,j)$ to every label $i<h$, and zero to the others. The checker verifies this by assigning $w$ to exactly $I ∩ [0,h)$ in each layer, testing its size against $t$ and summing the weights. This is the canonical list, written as steps.

Take any block partition. Group together all steps whose locations are strictly interior to the same block. The remaining steps stay constant on every block and are feasible as assigned. The step at 1 can be averaged freely since its single layer of weight and rank 1 includes all labels. Omit it from the grouping.

For a block $[a,b)$ write $D=b-a$. Let $G$ be its group of steps and $F_G$ the capacity from just the layers of $G$. For every label set $S$ put
$ Delta_G(S)=sum_(i in S)Y_i-D F_G(S), $
where $Y$ is $D$ times the sum of the averaged steps in $G$. For a step $h=2^j$ its contribution to $Y_i$ is
$ binom(9,j) cases(D & i<a, h-a & a<=i<b, 0 & i>=b). $

#result[
The finite check finds $Delta_G(S)<=0$ for every $S$ whenever $G$ misses 32. If a schedule has a failed cut $S$, the same $S$ must satisfy $Delta_G(S)>=D$ on some block crossing 32.
]

Indeed some averaged vertex has excess at least 1 on $S$. The excesses of the different groups add after dividing each by its own block length. Only one block can cross 32, so that block must account for at least a full unit.

#pagebreak()
= Enumerating the exceptional sets

For every block with a nonempty group, the verifier maximizes $Delta_G(S)$ subject to
$ L subset.eq S subset.eq U without X. $
Here $L$ and $X$ are disjoint sets of labels already forced in or out.

First count $sum_(i in L) Y_i-D F_G(L)$. In each layer the remaining rank is $max(0,t-|I ∩ L|)$. The extra contribution of a free set $T$ is its demand less the residual layer capacity it uses. This follows from
$ min(t,u+v)-min(t,u)=min(max(0,t-u),v). $

Join the source to free labels with capacities $Y_i$. Join those labels to the layers with capacities $D w$, then the layers to the sink with capacities $D w$ times the remaining rank. The maximum extra contribution equals total free demand minus the minimum cut. A free label of zero demand may be omitted from this maximization.

== The branching rule

The target is 1 for a block ending at or before 32 and $D$ for one ending after 32. In the first case the maximum must be less than the target. In the second case, prune the branch if the maximum is less than the target. Otherwise send the next label to $L$ and $X$ in turn. At a leaf record $L$.

In computing flow the program may stop once the current upper bound has fallen below the target. If it has not, it continues until there is no augmenting path. At a leaf the test is just direct arithmetic.

This enumerates every possible exceptional set. It uses all 62 labels, including labels outside the averaged block. The final step discards a set $S$ when #raw("mx(S)") is at most $F_s(S)$.

#pagebreak()
= The two ways the first schedule can fail

The verifier examines 1,300 blocks per schedule. It counts only intervals containing one of $2,4,8,16,32$ strictly inside them. For example, the intervals whose largest interior step is 32 have $32 dot 30$ choices of endpoints. The other counts are $2^2+4^2+8^2+16^2$.

#align(center)[#tbl((.9fr,1.4fr,1.45fr,1.4fr),
 [Schedule], [Blocks], [Sets recorded], [After #raw("mx")],
 [1], [1,300], [257], [2],
 [2], [1,300], [1,855], [566],
 [3], [1,300], [336], [10],
)]

These are counts of possible obstructions before taking account of the particular list $x$. On schedule 1 the only remaining sets, in the same bit convention as the masks, are
#blk[#raw("P = 0x1baa8ffff"+"\n"+"Q = 0x1eb058e27fffffff")]

The cut capacities are $F_1(P)=9181$ and $F_1(Q)=12663$. Hence we can select the schedule explicitly.

#result[
If $x(P)>=9182$, choose schedule 2. Otherwise, if $x(Q)>=12664$, choose schedule 3. In all other cases choose schedule 1.
]

The first schedule works in the last case by the calculation above. We next prove that the two replacements work whenever called. In the next calculation a label in the intersection contributes its width twice, as required when adding the inequalities.

#pagebreak()
= When to switch schedules

If schedule 1 fails on $P$ and schedule 2 fails on $T$, then
$ x(P)+x(T)>=F_1(P)+F_2(T)+2. $
For each of the 566 remaining sets $T$ of schedule 2, compute #raw("mx(P,T)") by the last-block recurrence. All but one are strictly below the required sum. The only exception is
#blk[#raw("E = 0x1fca0ffff")]
and $F_2(E)=9181$.

For $Q$ use schedule 3. All ten remaining sets $T$ have #raw("mx(Q,T)") strictly below $F_1(Q)+F_3(T)+2$. Thus schedule 3 always works when the rule selects it.

== The integer exception

The set $E$ consists of the first 16 labels together with these nine labels of $[16,33)$.
#blk[#align(center)[#raw("21   23   26   27   28   29   30   31   32")]]

The first 16 have total at most $H(16)=6947$. If they use all of that budget, the 17 entries of the next block have total at most
$ V=H(33)-H(16)=4226. $

If the first 16 leave $z$ units unused, trim up to $z$ units from the next block to bring its total down to $V$ or below. Remove from the last positive entry each time, preserving the order within the block. The selected entries lose at most $z$. Thus the lost head mass compensates for the trimming.

It suffices to show that among 17 decreasing nonnegative integers of sum at most 4,226, the nine selected entries have sum at most 2,234.

#pagebreak()
= A remainder of ten

Each decreasing list of 17 nonnegative integers is a sum of unit prefixes. Use the difference between successive entries as the multiplicity of the corresponding prefix, with zero after the last entry.

For length $i$ write $f(i)$ for the number of selected positions in that prefix and define the cost $delta(i)=9i-17f(i)$. Its values can be checked directly from the nine positions on the last page.

#align(center)[#tbl((1.25fr,1.8fr,1.55fr),
 [Length], [Profit $f(i)$], [Cost $delta(i)$],
 [1 to 5], [0], [$9i$],
 [6, 7], [1], [37, 46],
 [8, 9, 10], [2], [38, 47, 56],
 [11 to 17], [$i-8$], [$8(17-i)$],
)]

Charge each unit of unused budget a cost of 9. If the profit reached 2,235, the total cost would be at most
$ 9 dot 4226-17 dot 2235=39. $
Consequently the only allowed lengths would be 1 through 4, 6, 8 and 13 through 17.

A prefix of length 6 or 8 would leave at most two units of cost. All other prefixes would have length 17, with no unused budget. This gives residue 6 or 8 modulo 17.

Otherwise every allowed length costs at least eight times its distance to a multiple of 17. The same holds for a single unused unit counted as length one. The total budget must then be within four of a multiple of 17. Both conclusions contradict $4226 equiv 10 mod 17$.

Thus $x(E)<=6947+2234=9181$. The last possible failure disappears. The three schedules prove $B(9)>=62$, completing the proof.

#pagebreak()
= Checking the certificate

Run the following in the accompanying #raw("forest") folder with Python 3.9 or later and assertions enabled. The script uses the standard library.

#blk[#raw("python3 -B nine.py"+"\n\n"+"1300 257 2"+"\n"+"1300 1855 566"+"\n"+"1300 336 10"+"\n"+"OK 62 6947 4226 2234")]

The first three lines give the table on page 9. Each line records the number of block tests, the number of distinct sets found by branching and the number left by the individual bound. The three schedule masks, the two failed-cut candidates and the final exceptional set are all included in the script.

== A second integer check

The program uses a recurrence independent of the residue argument on page 11. Let $L(v)$ be the maximum profit from prefixes of total length at most $v$. Starting at $L(0)=0$, use
$ L(v)=max ( {0} union {L(v-i)+f(i) : 1<=i<=min(17,v)} ). $
Every nonempty collection has a last prefix, proving the recurrence. The implementation adds allowed lengths in order and permits repetitions. It gives $L(4226)=2234$.

This bound is attained on the block alone by 248 copies of the length-17 prefix and one copy of length 10. Hence the local calculation is exact.

The proof uses the five-test converse and the 31- and 32-label cases from #link(paper)[Karpelevitch’s paper]. The accompanying #link(desk)[public proof] contains the complete verifier for the additional calculation at nine tests.
