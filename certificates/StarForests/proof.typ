// opening
#import "style.typ": *
#let src = "https://arxiv.org/pdf/2609.38284v2"
#let ref(p) = src + "#page=" + str(p)
#let ask = ref(18)
#let mark(t) = text(fill: teal, weight: "bold", t)
#let small(t) = text(size: 10.6pt, fill: muted, t)
#let tab(cols,..items) = block(width:100%)[
 #set text(size:11.5pt)
 #set par(justify:false)
 #table(columns:cols,align:left+horizon,stroke:none,inset:(x:6pt,y:5pt),
   fill:(x,y)=>if y==0 {rgb("#deeeeb")} else if calc.even(y) {rgb("#f2f6f8")},
   ..items)
]
#show: body.with(title:"The dyadic support boundary for searching a star forest",
  number:"2609.38284", running:"Dyadic support", field:"Quantitative group testing", source:ask)
#set math.equation(numbering:"(1)")
#show math.equation.where(block:true): set block(above:.52em,below:.52em)
#show raw: set text(size:10pt)
#text(size:10.8pt,tracking:0.65pt,weight:"bold",fill:teal)[RESEARCH MANUSCRIPT  ·  17 DECEMBER 2026]
#v(.9em)
#text(size:26pt,weight:"bold")[The dyadic support boundary \
for searching a star forest]

#v(0.4em)
#small[Prepared by OpenAI Codex for Cameron-Lyons. Computer-assisted proof.]
#v(0.8em)

A hidden edge belongs to a disjoint union of stars. One test counts its endpoints in any set of vertices. How many stars can we handle in $k$ adaptive tests using only Aigner’s necessary inequalities as the criterion?

#result[
*Main theorem.* Let $B(k)$ be the largest number of stars for which these inequalities guarantee identification of the edge. Then
$ B(k)=2^(floor(k/2)+1) quad "for every integer" k>=10. $
Consequently the least budget from which the criterion is always sufficient for at most $n$ stars is $2 ceil(log_2 n)-2$ for every $n>=63$.
]

The first assertion answers #link(ask)[Fedor Karpelevitch’s Conjecture 6.1]. His obstruction supplies the upper bound. We prove sufficiency for every list of integer widths within the bound, including those with slack at all internal prefixes.

== Method

The main difficulty is the answer 1. It can retain every star, while using up a test. We give two ways to handle this outcome. One merges pairs of centres temporarily and later distinguishes the two copies. The other solves a shorter initial list at full capacity, then distributes the spare answers among the remaining stars. In each construction the choices for different answers must come from one legal first test. A single integral flow enforces this requirement.

Three finite cases start the induction. Appendix A gives the masks and the integer algorithm for all 28,668 block checks. The induction from 512 stars onward uses inequalities alone. All checks use integer capacities.

#pagebreak()
#heading(level:1,outlined:false)[Reading guide]

#outline(title:none, depth:1, indent:0pt)
#v(.3em)

#small[The induction uses the theorems of #link(src)[Karpelevitch, arXiv:2609.38284v2], as specified in §1. All estimates in §§2–12 concern the induction step. Appendix A can be read immediately after §1.]

== Where to check each part

#tab((1.02fr,2.52fr),
 [*Part*],[*Argument or check*],
 [§§3–5],[Try reverse pairs in the mixed branch. The list of exceptions appears at the end of §5.],
 [§§6–9],[Build an alternative mixed branch from a shorter saturated list and round all branches together.],
 [§§10–12],[Handle the exceptions by the number of high labels and by the overlap of their reverse pairs.],
 [Appendix A],[The two programs check the three starting cases from the masks on the final two pages.]
)

#small[The accompanying Lean files verify selected steps. #raw("TwoPrefix.lean") proves the two-prefix rank inequality in §2. #raw("Chords.lean") checks the crossing inequalities in §4. #raw("PairAllocation.lean") proves the two-colour interval assertion in Lemma 9.1. #raw("Excess.lean") checks the scalar estimates in §11. The overall induction is a written argument.]

#pagebreak()
= 1. The criterion and the induction

A star has a distinguished *centre* and a nonnegative integer number of leaves, its *width*. A test is any subset of the vertices. Its answer is the number of endpoints of the hidden edge in this subset. Call answers 0 and 2 pure and answer 1 mixed. The next subset can depend on the earlier answers. A list is *searchable* within a given budget if one such strategy always identifies the edge.

Write $F_k(s)=sum_(j=0)^k binom(k,j) min(s,2^j)$. A decreasing list of widths $w_1,...,w_n$ is *majorized* at budget $k$ if
$ sum_(i=1)^s w_i <= F_k(s) quad (0<=s<=n). $
Decreasing allows ties. The same inequalities then hold on arbitrary subsets of $s$ labels. We may pad a list with zeros. We call a majorized list *saturated* if its total is $F_k(n)$.

== Why the inequalities are necessary

Pad a successful search to exactly $k$ tests, using empty tests after identification. Fix the set of $j$ times with pure answers. There are at most $2^j$ possible words of answers. A centre can occur with just one such word, since at each step the past fixes its membership and hence its only possible pure reply. Distinguishing all edges on $s$ centres therefore requires the displayed inequalities.

Conversely, suppose a decision tree has fixed centre choices. Assign each leaf to a distinct word, compatible with its centre at every pure reply. At every test include that leaf exactly when its required answer is 2, or when its answer is 1 and the centre is outside. This realizes all words simultaneously. Leaves whose histories do not reach that test are irrelevant.

#result[
*Consequence of saturation.* For each specified set of $j$ pure times, a padded successful strategy on $n$ saturated labels uses exactly $min(n,2^j)$ words. Each individual bound must be tight, since their sum is the total number of leaves.
]

*Reduction to saturation.* For integer widths, call a subset tight when it attains its bound. The union and intersection of tight sets are tight, by concavity of $F_k$ and additivity of the widths. If the whole set is slack there is a label in no tight set. Increase its width by one. Repeat to full total, then sort. Discarding the added leaves after constructing the strategy preserves success.

#pagebreak()
== Inputs and order of induction

Let $cal(D)(p)$ mean sufficiency for up to $2^(p+1)$ labels in $2p$ tests and at every larger budget. We use the following results from Karpelevitch, with theorem numbers referring to #link(src)[version 2].

#tab((1.03fr,2.45fr),
 [*Input*],[*Use*],
 [#link(ref(1))[Theorem 1.1]],[Sufficiency through five tests at every support.],
 [#link(ref(2))[Theorem 1.3]],[Sufficiency at 16 labels from six tests and at 32 labels from eight tests.],
 [#link(ref(21))[Lemma A.1]],[Sufficiency at up to eight labels at every budget.],
 [#link(ref(13))[Theorem 4.1]],[At up to $2^(floor(k/2)+1)$ labels, alternating the centres in decreasing order allows a first test whose three children are majorized at $k-1$. At $k>=10$, one more label permits a counterexample.],
 [#link(ref(24))[Appendix A]],[A majorized list on 63 labels fails at nine tests.]
)

Given sufficiency at $2p$ tests on the claimed support, Theorem 4.1 propagates it to larger budgets by induction. At each step all three children have at most that support. Thus we need only the even budget. We have $cal(D)(p)$ through $p=4$. Appendix A supplies $p=5,6,7$ in order, using only earlier cases.

For the rest of the argument fix $p>=8$, assume $cal(D)(i)$ for all positive $i<p$, and take $2p$ tests on $2^(p+1)$ labels. The two pure branches of a balanced first test have at most $2^p$ labels. The induction hypothesis handles both as soon as their majorization inequalities hold. The mixed child has the full support and $2p-1$ tests. This is the child for which we need new constructions.

== An allocation fact

A layer on a set $I$ of labels has a bound $w$ per label and total bound $t w$. The amount available on a set $S$ is $w min(t,|I inter S|)$. A list of nonnegative demands can be supplied by several layers exactly when its sum on each $S$ is at most the sum of these bounds. Join a source to the layers, the layers to their labels and the labels to a sink, with capacities $t w$, $w$ and the respective demands. The assertion is max-flow min-cut, minimizing the side of each layer separately. Integer capacities admit an integer solution. Taking $t=2^j$ and $w=binom(k,j)$ gives precisely $F_k$.

// notation
#pagebreak()
= 2. The first test in normalized units

Use the notation
$ R=2^p=2h, quad h=2^(p-1)>=128, quad r=h/2, quad n=2R=4h. $
Pad to $n$, saturate, and put the widths in decreasing order. Write
$ A=binom(2p-1,p), quad alpha_j=binom(2p-1,j)/A, quad c=alpha_(p-2)=(p-1)/(p+1)>=7/9. $
Thus $alpha_(p-1)=alpha_p=1$. Every width is at least the last increment $u=sum_(j>p) binom(2p,j)$ of $F_(2p)$. Set $z_i=(w_i-u)/A$. For a list $y$ use $y(S)$ for a subset sum and $y[s]$ for the sum of the first $s$ entries.

== Ranks

For real $x>=0$ define
$ G(x)=sum_(j=0)^(p-1) alpha_j min(2^j,x), quad Q(x)=G(x)-min(h,x), $
$ H(x)=sum_(j=0)^p binom(2p,j)/A min(2^j,x). $
Write $W=G(h)$, $V=Q(r)=W-h$ and $K_0=W+2V$. Both $G$ and $Q$ are increasing in the weak sense and concave. They are constant from $h$ and $r$ respectively. We have $c r<=V<c h$ by the geometric sum. Define $g_i=G(i)-G(i-1)$ and $q_i=Q(i)-Q(i-1)$.

The hypotheses give $z[s]<=H(s)$ with equality at $s=2R$. By Pascal’s identity, for integer $0<=s<=R$,
$ H(s)=s+G(s)+G(floor(s/2))+G(ceil(s/2)), $ <rankH>
$ K(s):=H(s)-2s=G(s)+Q(floor(s/2))+Q(ceil(s/2)). $
In particular $K$ is constant at $K_0$ from $h$ to $R$ and its last slope before $h$ is $1+c$. We have $H(h)=3W$ and $H(2R)=3W+R$. A useful estimate for $0<=l<r$ is
$ W-G(2l+1)-q_(l+1) >= h-2l-1-c. $ <slope>
The top term of $G$ supplies $h-2l-1$. In $q_(l+1)$ put aside $c$. Every remaining term $alpha_j$ has $2^j>l$ and is paid by $alpha_(j+1)(2^(j+1)-2l-1)$ in $W-G(2l+1)$.

#pagebreak()
== What remains after paying the baselines

The two pure colours will always have $R$ labels each. Put
$ u' = sum_(j>p) binom(2p-1,j), quad u''=u'+A. $
Pay $u''$ to each label in its pure branch, and $u'$ to it in the mixed branch. This uses $u''+u'=u$ actual leaves per label. A centre of colour 1 belongs to the initial test and a centre of colour 0 does not. Each of its leaves may independently be routed to the corresponding pure outcome or the mixed one.

In the units of $z$, the pure rank on either colour is now $G$. The mixed rank on the full list is $G(s)+min(R,s)$. The available totals are $W,W,W+R$. Their sum is the total demand. Our task is to route it in a way that makes the mixed child searchable.

#result[
*Integrality convention.* It suffices to exhibit a real allocation in a network with capacities integral after multiplication by $A$. Use an integral maximum flow in those original units. A saturated total stays saturated. Every auxiliary bound that must survive rounding will be made a capacity of this final network. Real quotas used only to establish existence need not be preserved.
]

== Alternating the colours

Use colour 0 on the odd positions and 1 on the even ones. For any subset $I$ with counts $k,l$ in these colours put $i=k+l$. The alternating cut of #link(ref(13))[Theorem 4.1] implies
$ z(I)<= G(k)+G(l)+G(i)+min(R,i). $ <alt>
In fact the same inequality applies to any subset of a prefix on which we keep that alternation, even when the rest of the colouring is later changed. All that matters is the existence of the original cut on the original list.

For $k,l<=h$ we need an estimate which retains prefix slack. The following version of the coefficient argument in #link(ref(20))[Appendix A.1] gives that refinement. Use indices
$ (e_0,e_1)=cases((2k-1,2l+1) & "if" k>l, (2k,2l) & "if" k<=l). $
Ordering gives $2z(I)<=z[e_0]+z[e_1]$. To see this, take the first $k$ odd and first $l$ even positions. In the unmatched part, each selected term is bounded by the term immediately before it, apart from a single end term already counted twice in the odd-prefix formula.

#pagebreak()
== The two-prefix estimate

We claim that for the indicated indices
$ H(e_0)+H(e_1)<=2(G(k)+G(l)+G(i)+i). $ <twoprefix>
For the even indices this follows from the identity for $H$ and concavity of $G$. For $k>l$, put $a=k$, $b=l$. For any real $v$ write $v_+=max(v,0)$. Set
$ U_j=(2a-1-2^j)_+ +(2b+1-2^j)_+, $
$ T_j=(a+b-2^j)_+ +(a-2^j)_+ +(b-2^j)_+. $
Expand each minimum as $min(t,x)=x-(x-t)_+$. By Pascal’s identity, the right side of @twoprefix minus its left is
$ sum_(j=0)^(p-1) alpha_j C_j, quad C_j=U_j+U_(j+1)-2T_j. $
The endpoint $U_p$ is zero. When $a=1,b=0$ the difference is zero. Otherwise $C_0$ is $-1$ if $b=0$ and zero if $b>0$. For $j>=1$ write $t=2^j$. Direct substitution gives the table.

#tab((1.32fr,1.12fr),
 [*Condition*],[*$C_j$*],
 [$b>=t$ or $a<=t/2$],[$0$],
 [$t/2<=b<t$],[$-1$ if $a>t$, otherwise $0$],
 [$b<t/2<a<=t$],[$min(2a-1-t,t-2b-1)>=1$],
 [$b<t/2$ and $a>t$],[$t-2b-2>=0$]
)
There is at most one negative coefficient. If it occurs, the index $j'=ceil(log_2 a)$ is larger, is at most $p-1$, and has $C_(j')>=1$. The binomial weights increase up to this point, so the weighted sum is nonnegative. This proves @twoprefix without any rounding loss.

In particular with $delta_s=H(s)-z[s]$ the alternating estimate for $i<=R$ can be sharpened by subtracting $(delta_(e_0)+delta_(e_1))/2$ from its right side when $k,l<=h$. On subtracting $2$ per entry one obtains the identical refinement with rank $K$ on the left and $Q(k)+Q(l)+G(i)$ on the right. The latter also holds for the positive parts $(z_i-2)_+$, using their own prefix slacks against $K$ and stopping at the last positive term.

#small[All subset counts in the proof are integers, even when the allocations are real.]

// pair
#pagebreak()
= 3. Two copies of a centre

Partition the $2R$ labels into two colours of size $R$ and also into $R$ pairs. These partitions can be chosen independently. Suppose that for every set $S$ of labels with colour counts $P,N$ and meeting $t$ pairs,
$ z(S)<=G(P)+G(N)+G(t)+t. $ <pair>

#result[
*Pair criterion.* Under @pair the given forest is searchable in $2p$ tests.
]

Give each pure colour the layers of $G$. Give the mixed branch the layers of $G$ on the pairs as recipients, together with a unit per pair. In each such layer a pair can divide its allocation arbitrarily between its members. In the flow network insert a node with the layer’s individual capacity for each pair, followed by unrestricted arcs to its members. The cut criterion is exactly @pair. Hence an integral allocation exists in original units. All totals are saturated.

The pure lists are majorized on $R$ labels in $2p-1$ tests and hence searchable. To treat the mixed list, first replace each pair by one parent. Give that parent width $u''$ plus the actual amount from the mixed $G$ layers for this pair. This is a saturated majorized list on $R$ labels with $2p-1$ tests. Take a padded successful strategy by induction.

== Separating the copies

Until and including the $p$th pure answer, both copies use the parent’s centre decisions. At the next test after those pure replies the parent is known. Indeed, truncate the set of pure times to those first $p$ and continue with mixed replies. Every parent has one word for this pattern. Two parents with the same prefix would have the same word, an impossibility.

Once the parent is known, give its two copies opposite centre decisions until another pure answer distinguishes them. Further centre decisions may be fixed arbitrarily. Thus every pattern with more than $p$ pure times supplies one word per copy, accounting for $u'$ leaves per copy. For a pattern with at most $p$ pure times the original words are still available to either copy, since all replies after a possible $p$th pure answer are mixed.

For a given parent the latter words number exactly $A$ plus its allocation from $G$. Assign them to the two copies as directed by the flow. The realization argument of §1 implements these words. This proves the criterion.

#pagebreak()
== When the pair criterion applies

Use alternating colours and pair position $i$ with $bar(i)=2R+1-i$. Thus the two members have opposite colours. Define
$ ell_i=min(1,z_i), quad Lambda=sum_i ell_i. $
We first show that @pair always holds if $t<=h$, and for every $t$ if $Lambda>=3h$. We call the latter condition the density condition.

If no pair contributes twice, $t=P+N<=R$ and @alt suffices. In general
$ max(P,N)<=t, quad v=P+N-t<=min(P,N). $
Here $v$ is the number of doubly selected pairs.

== Large colour counts under the density condition

First each pair satisfies $ell_i+ell_(bar(i))>=1$. Suppose otherwise for $i<=R$, and put $x=ell_i<1$. The middle $4h+1-2i$ entries starting at $i$ are at most $x$. The last $i$ are at most $min(x,1-x)$. For $i<h$ the entire mass from $i$ on is at most $4h+1-2i$. But the prefix bound makes it at least $2h+3(h-i+1)$, since the slope of $H$ up to $h$ is at least 3. For $i>=h$ we obtain
$ Lambda <= i-1+(4h+1-2i)x+i min(x,1-x). $
The maximum on $[0,1]$ is attained at $0,1/2$ or 1. The values there are $i-1, 2h+(i-1)/2, 4h-i$. Equality with $3h$ would require $i=h$ and $x=1$. This proves the assertion.

Suppose one colour count is at least $h$. Call the other $N$. Since $t>=h$ we only need the complement of $S$ to have mass at least
$ (R-t)+W-G(N). $
Each completely omitted pair supplies 1. This suffices when $N>=h$. If $N<h$, write $Y_i=(z_i-1)_+$ and give each pair score $b_i=ell_i+ell_(bar(i))-1 in [0,1]$. For every omitted label in the second colour count an additional $Y_i+b_i$. On a completely omitted pair this plus 1 is at most the pair mass. On a singly omitted label it is at most that label’s mass.

The scores counted total at least $Lambda-R-N>=h-N$. This suffices for $r<=N<h$.

#pagebreak()
== The smaller count below $r$

The prefix sums of $Y$ through $h$ are at most $H(s)-s$ at length $s$, by stopping at the last positive term. In either colour, omitting all but $N$ labels leaves at least half the $Y$ mass beyond position $2N+1$. This follows by taking the first $N$ of that colour and grouping successive remaining positions in pairs, using the decreasing order.

Thus for $N<r$ it suffices that
$ Lambda-R-N+(3W+R-Lambda-H(2N+1)+2N+1)/2 >= W-G(N). $
Use @rankH. After cancellation it suffices that $Lambda-R>=2N+g_(N+1)$, since $G(2N+1)<=W$. For $N>=r/2$ use $g_(N+1)<=1+c<=2$, and for $N<r/2$ use $g_(N+1)<=p<=h/2$. This proves @pair under the density condition when either colour count reaches $h$.

== Plan for the other counts

For the next section order the two counts as $P<=N<=h$, and assume $v>=1$. We treat two settings together.

#tab((1.05fr,1.4fr,1.35fr),
 [*Setting*],[*Hypotheses*],[*Bound on prefix sums*],
 [Small pair count],[$t<=h$],[$H$],
 [Density],[$Lambda>=3h$],[$H$ up to $h$, then slope 1 until the full total]
)
For the second row, $sum_i Y_i=3W+R-Lambda<=3W-h$, so after $h$ the bound $3W+s-h$ at length $s$ is valid. Its intersection with the total occurs at $3h$. In both settings the prefix bound is concave and ends at the total.

The key point will be to bound the cost of selecting both members of some pairs. A selected label late in the order can only be paired with one early in the order. The next section makes this observation quantitative using the concave majorant of the selection counts.

// shortpair
#pagebreak()
= 4. Subsets meeting few pairs

We continue in the two settings of §3. Let $s=P+N=t+v$ and $f(x)$ count selected positions through $x$ on the integers from 0 to $4h$. Interpolate linearly. Let $C$ be its least concave majorant. This is a polygon with endpoints $(0,0)$ and $(4h,s)$ and corners on the graph of $f$. It is nondecreasing and lies below each of the following affine bounds for $f$,
$ C(x)<=min(x,s,P+(x+1)/2). $ <envelope>
The third bound counts the less frequent colour, then bounds the other by alternation. Also $f(x)<=t$ for $x<=2h$, because each reverse pair occurs at most once there.

== Summation by parts

Let $H_*$ denote the chosen prefix bound. Write $Delta C_i=C(i)-C(i-1)$ and similarly for $H_*$. Summation by parts and the decrease of $z$, then of $Delta C_i$, give
$ z(S)=sum_i z_i Delta f_i <=sum_i z_i Delta C_i <=sum_i (Delta H_*)_i Delta C_i. $
The endpoints match in each comparison. A summand $min(x,y)$ of $H_*$ contributes $C(y)$ to this last bound.

Both prefix bounds contain the terms $alpha_j(min(x,y)+min(x,2y))$ for $y=2^j<=r$. What remains is $min(x,h)+2min(x,2h)$ for $H$, and $2min(x,h)+min(x,3h)$ under the density condition. Put
$ L_y=min(P,y)+min(N,y)+min(t,y)-C(y)-C(2y). $
Subtracting these contributions from @pair, we need
$ sum_(j=0)^(p-2) alpha_j L_(2^j)>=E, $ <target>
where the required right side is
$ E=cases(C(h)+2C(2h)-3t-v & "for" t<=h "using" H, 2C(h)+C(3h)-s-t-min(t,h) & "under density"). $ <E>
In the density case with $t>h$ we have $E<=h-t<=-1$. For $t<=h$ write
$ X=C(h)-t, quad Y=C(2h)-t. $
The first expression for $E$ is $X+2Y-v$. The second is at most $2X$.

#pagebreak()
== A chord through $h$

Assume $X>0$. Necessarily $t<h$. Let $a<h<b$ be the endpoints of the linear segment of $C$ through $h$, with both endpoints touching $f$. We have $b>2h$. Set
$ d=h-a, quad e=t-f(a), quad u=f(b)-t, quad x=u-e. $
The weight of $b$ at $h$ is less than half, so $0<=e<u<=v$. In particular $x$ is a positive integer.

At least $u$ pairs are complete by $b$. At most $e$ of these have their left member past $a$, since $f(a)=t-e$ distinct pairs are represented by then. Thus $x$ left members lie between $4h+1-b$ and $a$ inclusive. It follows that
$ b>=4h-a+x>3h, quad b-a>=D:=2h+2d+x. $
The two expressions in @E agree, since the chord contains $h,2h,3h$. Its slope is $(x+2e)/(b-a)$. Substituting at $h$ and $3h$ gives
$ X<= (d x-(2h+x)e)/D, $ <Xchord>
$ E<= ((d-x)x-(4h+2d+4x)e)/D -(v-u). $ <Echord>
We also have $E<=X$. Use the same chord directly. With its actual slope $lambda$, $E-X=2X+2h lambda-v$, and
$ 2X+2h lambda=(2d+2h)lambda-2e<=x<=v. $

For any $0<=y<=h$ we also have
$ (C(y)-t)_+ <= ((y-t)_+ v)/(4h-2t+v)<= (y v)/(4h). $ <chord>
Indeed a positive left side requires $y>a$. It is at most
$ (y-a)(x+2e)/(4h-2a+x)-e. $
This expression decreases with $a$ and $a>=t-e$. Replacing $a$ by $t-e$ gives numerator $(y-t)x-(4h-2y)e$ over denominator $4h-2t+2e+x$. Drop the negative term and use $x<=v$ to obtain the first bound. The second follows from $y<=h$. If $X<=0$, @chord holds trivially.

#pagebreak()
== The lower powers

At each dyadic $y<=r$ the following alternatives follow from @envelope and @chord.

#tab((.83fr,1.37fr,2.1fr),
 [*Counts*],[*Bound*],[*Reason*],
 [$N<y$],[$L_y>=5v/8$],[Use @chord at $2y$ and, if $t<=y$, at $y$. Otherwise use $C(y)<=y$.],
 [$P>=y$],[$L_y>=0$],[$C(y)+C(2y)<=3y$.],
 [$P<y<=N$],[$L_y>=y-C(y)-1/2$],[$C(2y)<=P+y+1/2$.]
)
In the third row we also have $L_y>=y/2-P-1$. Since $P>=v>=1$, a loss is possible only at the single power with $y/2<=P<y$. It is at most $1/2$ in that term. If $y<r$, then $P<r/2$ and the loss measured in units of $alpha_(p-2)=c$ is at most
$ b_0=alpha_(p-3)/(2c)=(p-2)/(2(p+2))<1/2. $ <smallloss>
For $p<=10$ this is at most $1/3$. We can therefore dismiss the density case $t>h$ immediately.

== When the upper terms already give enough

Suppose $t<=h$, $X<=0$ and $E<=X$. This covers the density case, and the first case of @E when $2Y<=v$. If $P>=r$ there is no loss. If $N<r$ the term $L_r>=5v/8$ covers any smaller loss by @smallloss. For $P<r<=N$, put $delta=P+r-t$. Then
$ L_r=delta-X+r-C(r). $ <Lr>
If $delta<0$ then $X<=delta+1/2<=-1/2$ by @envelope, which suffices. If $delta>=0$, a loss below $r$ requires $P<r/2$, whence $r-C(r)>=1/2$. This proves @target in all these cases.

== A reduction for later use

Suppose $N<r$ and $v=1$. If a loss at $y<r$ is not already covered by terms strictly between $y$ and $r$, then $t>=h/3$. To see this, for $y<r/2$ consider $2y$. If $N<2y$ it pays the loss. Otherwise $L_(2y)>=y-P-1$, so only $P=y-1$ remains. If $4y<r$, that power pays by the same bounds. For $y=r/2$ use $P>=y/2,N>=y$, and for $y=r/4$ use $P=y-1,N>=2y$. Both give $t=P+N-1>=3h/8-2>=h/3$.

// short-chord
#pagebreak()
== Completing the case $X>0$

Here $E<=X$. For $P>=r$, all lower terms are nonnegative and $L_r>=h-t-X$. By @chord, $X<=(h-t)/3$, since $v<=t<h$. Thus $c L_r>=X$.

For $N<r$, the remainder after paying $E$ from $L_r$ in units of $c$ is at least $(5/8-9/28)v$ by @chord. This covers @smallloss if $v>=2$. At $v=1$ we can assume $t>=h/3$ by the preceding reduction. Now $X<=1/5$ and $(C(r)-t)_+<=1/20$, by @chord. In particular $L_r>=3/4$. The margin $3/4-1/(5c)$ is at least $b_0$, using $b_0<=1/3$ for $p<=10$ and $c>=5/6$ thereafter.

It remains to treat $P<r<=N$. Here $delta=P+r-t>=0$ by @envelope and integrality. In @Lr the term $r-C(r)$ pays any smaller loss as before. It suffices to prove
$ c X+E<=c delta. $ <cross>
From $t-e=f(a)<=P+(a+1)/2$ obtain $d<=B+2e$ where $B=2delta+1$. By @Xchord and @Echord, using $c<=1$,
$ D(c X+E)<=((1+c)d-x)x-2(1+c)e x-(v-u)D. $ <jointchord>
For $delta>=1$, subtract $D c delta$ and consider the coefficient $(1+c)x-c(B-1)$ of $d$. If nonpositive we are done. Otherwise substitute $d<=B+2e$ and discard the remaining nonpositive terms involving $e$, $v-u$ and $-x c delta$. This yields
$ D(c X+E-c delta)<=((1+c)B-x)x-c(B-1)(h+B). $
The first product is at most $(1+c)^2 B^2/4<=(64/63)c B^2$ since $7/9<=c<=1$. Finally $3<=B<=h+1$ and $B^2/63+B<=h(B-1)$ by checking both endpoints of this interval. This gives @cross.

== The equality edge $delta=0$

Now $B=1$. Substitute $d<=1+2e$ in @jointchord. The result is nonpositive if $x>=2$, and for $x=1$ the term $-(v-u)D$ suffices unless $v=u=1$. Then $e=0$ and $d=1$ since $d$ is a positive integer.

#pagebreak()
In that final case the first $h-1$ positions contain $t=P+r$ selected labels. All $r$ odd positions there, and all $P$ of the less frequent colour, must be selected. The one extra label is odd and paired with an even position at most $h-2$. Hence $b>=3h+3$. The slope is at most $1/(2h+4)$, giving
$ c X+E<=(2h+3+c)/(2h+4)-1<=0. $
This completes @cross and the density case.

== The chord through $2h$

We now have $t<=h$, $X<=0$ and $Y>v/2$ in the first case of @E. Put $w=-X$. Use endpoints $a<2h<b$ of the chord through $2h$, with $f(a)=t-e$, $f(b)=t+u$ and slope $lambda$. Then $0<u<=v$. The weight of $b$ at $2h$ exceeds $1/2$, so $a+b<4h$. At least $u$ pairs are complete by $b$, and all their left endpoints lie past $a$. Hence $e>=u$.

We have $b>=2h+u$ and $a>=t-e$. Evaluating at $2h$ from either end gives
$ Y<=u(1-lambda), quad Y<=(2h-t+u)lambda-u. $
For the second use $lambda<1/2$ from the first. The extended chord lies above $C$, so $w>=h lambda-Y$. The two upper bounds meet at $lambda=2u/D'$ with $D'=2h-t+2u$. Thus
$ w>= (t u)/D', quad E=2Y-v-w <= u-v+(2u(h-t-u))/D'. $ <middle>
Indeed $h lambda-Y$ is minimized, and $3Y-v-h lambda$ maximized subject to these two bounds, at the crossing. If $t<=r$ the same calculation using $(2h-r)lambda-Y$ gives $t-C(r)>=(h+t)u/D'$.

If $P>=r$ then $h-t<=v$, so @middle gives $E<=0$ and we are done. For $N<r$ and $t>=r$ we have $L_r>=v+w$, $w>=u/5$ and $E<=2u/3$. The margin in units of $c$ is at least $(1+1/5-2/(3c))v$, enough to pay $b_0$ if $v>=2$. At $v=u=1$ use $w>=h/(3h+4)>3/10$. Now $1+3/10-2/(3c)>=b_0$, splitting at $p=11$ as before.

#pagebreak()
== Final comparisons for the chord through $2h$

If $N<r$ and $t<r$ then
$ L_r>=v+(h+2t)u/D'>=v+u/2, quad E<=u. $
For $v>=2$ the margin $(3/2-1/c)v$ suffices for $b_0$ by splitting at $p=11$. At $v=1$ use the earlier reduction to $t>=h/3$. Then $(h+2t)/D'>=5/7$ since $D'<=2h+t$. Again $1+5/7-1/c>=b_0$.

Suppose finally $P<r<=N$ and write $m=t-P-r$. By @Lr, $L_r=w-m+r-C(r)$. If $m>u$, then $w>=m-1/2$ and $E<=u-w<=-1/2$, which covers any loss. Otherwise it suffices to show $c(w-m)>=E$ since $r-C(r)$ pays smaller losses.

The bound $f(a)<=P+(a+1)/2$ gives $a>=h+2m-2e-1$. From the supporting line and $e>=u$ we obtain
$ w>=e-(2e-2m+1)lambda>=u-(2u-2m+1)lambda. $
If $1<=m<=u$ this gives $w-m>=-lambda$ and, by $Y<=u(1-lambda)$,
$ E<= (1-2m)lambda<=-lambda. $
If $m=-d<=0$, use also $w>=(h+u)lambda-u$. Then
$ c(w+d)-E >= c d-u+2u lambda+(1+c)max(L_1,L_2), $
$ L_1=u-(2u+2d+1)lambda, quad L_2=(h+u)lambda-u. $
Multiply by $D''=h+3u+2d+1$. In the last term take $L_1,L_2$ with respective coefficients
$ 2u+(1+c)(h+u), quad (1+c)(2u+2d+1)-2u. $
They are nonnegative with sum $(1+c)D''$. The slope cancels, giving the lower bound
$ c d(h+2d+1)+c u(h-u-1)+(c-4)u d-2u. $
Using $h>=2u$, $c>=7/9$ and then completing a square, this is at least
$ c (u^2-15/7 u d+2d^2+u(h-2u)-25u/7) \
 >= c u(h-2u+167u/392-25/7)>=0, $
since the last bracket is at least $167h/784-25/7$ and $h>=128$.

#result[
*Conclusion of §§3–4.* Reverse pairs satisfy @pair for every set meeting at most $h$ pairs. Under the density condition they satisfy it for all sets. $square$
]

// long
#pagebreak()
= 5. Subsets meeting more than $h$ pairs

By §4 we can assume $Lambda<3h$ and $t>h$. If $z_R<=1$ we will use §7 instead. For now let $z_R>1$ and put
$ v_i=z_i-2, quad u_i=(v_i)_+, quad d_i=(-v_i)_+, quad T=|{i:z_i>=2}|. $
Write $tau=z_R-2$, $lambda=z_(R+1)$ and $cal(L)=sum_(i>R) z_i$. Then
$ sum_(i<=R) v_i=K_0-cal(L), quad v[s]<=K(s) quad (s<=R). $
Call the first $R$ positions the first half. The larger colour count in our set is at least $r$, since the two counts sum to at least $t>h$.

== Filling a colour

If $tau>=0$, add every missing first-half label of the larger colour. Its pure rank increases by at most 1 per addition and the mixed rank by at most 1 since $t>h$. The demand increases by at least 2. Thus it suffices to verify the enlarged set. If $tau<0$, this procedure still works when the larger count is at least $h$, since the pure rank then stays constant. We defer the case of two counts below $h$ with $tau<0$.

Let $C$ be the other colour, with $k$ first-half and $j$ second-half labels selected. Put $q=k+j$. As in §3 we need the omitted mass to cover $R-t+W-G(q)$. Count 1 for each omitted pair. In addition, on the omitted labels of $C$ count
$ cases(1+v_i+min(1,z_(bar(i))) & "in the first half", z_i & "in the second half"). $
This is valid pair by pair. A wholly omitted pair necessarily has its first member in $C$. A singly omitted label can pay its score alone.

For $q>=h$ there is nothing more to prove. For $r<=q<h$ the target for the extra scores is $h-q$. When $tau>=0$ this follows from the first half alone. When $tau<0$, define for either colour
$ J_C=sum_(i<=R, i in C) (d_i-min(1,z_(bar(i))))_+, quad D_C=sum_(i>R,i in C) min(1,z_i). $
Clipping all scores at 1 leaves total $h-J_C+D_C$ before deleting the $q$ selected labels. Thus $J_C<=D_C$ suffices in this range.

#pagebreak()
== A common estimate for $q<r$

Let $X$ sum $v_i$ over omitted first-half labels of $C$, $E$ sum their clipped mate values, and $B$ sum the omitted second-half labels of $C$ in the $z$ scale. Write $d=r-k$. Failure requires
$ (h-k)tau<=X, quad X+B+E<V-Q(q)-j<=V-Q(k)-(1+c)j. $ <fail>
A lower bound on $X$ comes from omitting all but the first $k$ entries of this colour in the first half. In colour 0, twice the remaining sum dominates the sum beyond $2k$, by alternation. In colour 1 use the suffix beyond $2k+1$, whose unpaired last term is $tau$. Thus
$ cases(K_0-K(2k)<=2X+cal(L) & (C=0), K_0-K(2k+1)<=2X+cal(L)-tau & (C=1)). $ <suffix>
On the second half the two colour sums differ by at most $lambda$, with colour 0 larger, so
$ cal(L)<=2B+(2j+C)lambda, quad lambda<=2+tau. $
Using $K(2k+1)=G(2k+1)+2Q(k)+q_(k+1)$, we deduce
$ W-G(2k+1)-q_(k+1)+2E < 2+tau_+ +2(1-c+tau)j. $ <longtest>
For colour 0 one may drop $tau_+$, using monotonicity of $K$. For colour 1 the extra $-tau$ in @suffix cancels the corresponding part of the last tail term.

== When $z_R>=2$

Now $tau>=0$. If $k<r/2$, the left side of @longtest is at least $h/2-p$. By concavity $V-Q(k)<=c(h-k)$ since $Q(0)=0$, $Q(h)=V<c h$. Thus
$ tau<c-((1+c)j)/(h-k). $
The right side of @longtest is at most $3+h/(2(1+c))<=3+9h/32$ by maximizing the resulting quadratic in $j$. But $h/2-p>3+9h/32$ for $p>=8$, first at 8 and thereafter by doubling $h$.

For $r/2<=k<r$ the left side is $2d-1-c+2E$. By @fail,
$ tau< c d/(r+d), quad j<d/2. $
In particular $tau<c/2$, so the right side is at most $5/2+11d/18$. This rules out $d>=4$.

#pagebreak()
At $d=3$ use $tau<3/r$ and $j<=1$. The right side is then at most $2+9/r+2(1-c)<4$, while $5-c>=4$. At $d=2$ we have $j=0$ and $tau<2/r<1-c$, also impossible.

At $d=1$ we have $j=0$, $X+B+E<c$ and $1+c<=2X+cal(L)$ by @suffix, using the weaker odd-length prefix and $tau>=0$. If $C=0$, then $cal(L)<=2B$. If $C=1$ and position $R$ is omitted, its clipped mate value is below 1 because $E<c$. Hence $cal(L)<=2B+E$. Either conclusion is impossible. If $R$ is selected in colour 1, omit it in applying @suffix, so that $k$ decreases by one and $X$ increases by $tau$. This gives
$ 3(1+c)<=2(X+tau)+cal(L)<2c+2+3tau, $
contradicting $tau<1/r$. This proves the pair criterion for $z_R>=2$.

== When $1<z_R<2$ and a colour count reaches $h$

Write $sigma=-tau=2-z_R$. For $k<r/2$ we have $h/2-p>2+(1-c)h$ and $j<r$. Hence @longtest is impossible. For $k>=r/2$ we have $j<=d-1$ and
$ 2d-1-c+2E<2+2(1-c-sigma)j, $
impossible for $d>=3$. At $d=2$ this also excludes $j=0$. If $j=1$, @fail gives $X+B+E<c-1$.

- In colour 0, @suffix gives $4(1+c)<=2X+cal(L)$ while $cal(L)<=2B+2lambda$, a contradiction.
- In colour 1, if $R$ was selected, remove it in @suffix. We get $5(1+c)<=2(X-sigma)+cal(L)+sigma$ while $cal(L)<=2B+3lambda$, also impossible.
- Otherwise $E>=min(1,lambda)$, and
  $ 3(1+c)<=2X+cal(L)+sigma \
    <2(c-1)+3lambda+sigma-2min(1,lambda)<=2(c-1)+4, $
  using $lambda+sigma<=2$. This too is impossible.

#pagebreak()
== The last possible exception

At $d=1$ we have $j=0$ and $X+B+E<c$. In colour 0 the bound $1+c<=2X+cal(L)$ and $cal(L)<=2B$ are incompatible. In colour 1, removing $R$ if selected would give
$ 3(1+c)<=2(X-sigma)+cal(L)+sigma <=2X+2B+2-2sigma, $
again impossible. Thus $R$ is omitted and $E>=min(1,lambda)$. It follows that
$ 1+c<=2X+cal(L)+sigma<2c-2E+lambda+sigma. $ <endcase>
This requires $E<1$, $lambda<1$ and $lambda<sigma-(1-c)$. In particular there are no labels above 1 in the second half. We retain the information $E<1$ for §7.

== The two counts below $h$

For the rest of this section assume $1<z_R<2$. Write
$ b=|{i>R:z_i>1}|, quad L=sum_(i>R+b) z_i, quad D=b+L=Lambda-R<h. $
Let $x_i=min((z_i-1)_+,1)$, and set
$ omega_i=(x_i+x_(bar(i))-1)_+, quad Omega=sum_(i<=R) omega_i, quad Delta=K_0-sum_i u_i. $ <omega>
We have $Delta>=0$ by the prefix bound at $T<R$. Positive overlap $omega_i$ requires both members above 1. Such pairs lie in positions $R-b+1,...,R+b$, entirely past $h$.

Take the larger colour count $P>=r$ and the smaller $q$, in colour $C$. Both counts are less than $h$. The desired bound is
$ z(S)-|S|-t<= W+V+Q(q). $
Indeed $G(P)=P+V$ and $t>h$. The contribution to the left from a pair is at most $u_i+u_(bar(i))+omega_i$, by checking the two single choices, both and neither. If the member of colour $C$ is absent, subtract its $u$ and the entire overlap from this bound.

For $q>=r$ it therefore suffices that $Omega<=Delta$. Suppose this holds. We finish the bound for $q<r$ on the next page.

// longsummary
#pagebreak()
== Paying for overlaps

It remains to prove, when $q<r$,
$ Delta+sum_(i in C without S) u_i >= V-Q(q)+sum_(i in C inter S) omega_i. $ <pay>
Let $m$ selected labels of colour $C$ have positive overlap and put $k=q-m$, $alpha=q_(q+1)$. If some such label has $u_i>=alpha$, so do the $r$ labels of that colour up to $h$. Their omitted mass is at least $(r-q)alpha>=V-Q(q)$. The term $Delta$ covers all overlaps.

Otherwise remove the largest $k$ entries of $u$ in this colour and allow at most $m alpha$ more for the selected overlapping labels. By the alternating suffix bound for nonnegative lists,
$ sum_(i in C without S) u_i >= (K_0-Delta-K(2k+1))/2-m alpha. $
Here $u[s]<=K(s)$ by stopping at $T$. In @slope the lower bound is at least $h-2k-2>=2m$ since $q<r$. Substituting $K(2k+1)=G(2k+1)+2Q(k)+q_(k+1)$ and using $Q(q)-Q(k)>=m alpha$ gives @pay. Each overlap is at most 1.

#result[
*Cases still requiring a construction.* The preceding argument proves searchability unless $Lambda<3h$ and one of the following holds.
- There are fewer than $R$ entries of $z$ above 1.
- We have $1<z_R<2$, $b=0$, and $J_C>D_C$ for some colour or the exception in @endcase occurs.
- We have $1<z_R<2$, $b>=1$, and either $Omega>Delta$ or $J_C>D_C$ for some colour.

In the last two rows $D=b+L<h$, and $T$ counts the entries at least 2. All these cases will use a saturated initial segment in the mixed branch.
]

When $1<z_R<2$, two accounting identities will recur. Write $U=sum_(R<i<=R+b)(1-d_i)$ and $A_0=b-U$. We have
$ sum_(i<=R)d_i=D+U-Delta, quad Delta>=(1+c)(h-T)_+. $ <slack>
The first follows by summing $z_i=2+u_i-d_i$ on the first half and using $cal(L)=D+U$. The second follows from the slope of $K$ before $h$ and the prefix at $T$.

// extensions
#pagebreak()
= 6. Extending a saturated strategy

This section is a recursion inside the induction. Denote the outer parameter by $p_0$. Here $p$ may decrease, $R=2^p$ and $0<=q<p<=p_0$. There are $p+q$ tests. At the first use we have $(p,q)=(p_0,p_0-1)$.

Take a saturated searchable initial list, the *head*, on $t$ labels with $R/2<=t<=R$. Put $a=R-t$. Append $R+a$ labels of widths
$ u_*+T_* x_i, quad u_*=sum_(j>p) binom(p+q,j), quad T_*=binom(p+q,p), $
where $0<=x_i<=1$, $sum_i x_i=a$ and the widths are integral. Call $a$ the number of free places. The resulting list is majorized. Indeed the head widths are at least $u_*+T_*$ by saturation. After the head the increments of the rank are $u_*+T_*$ for $a$ places and $u_*$ for $R$ places. These dominate the appended list at every prefix.

When $p<=2$, use the eight-star converse. When $q=0$, the increments are binary and the baseline is zero. Head saturation leaves exactly $a$ unused answer words consisting only of pure replies. Give one to each new leaf, choosing its centre accordingly.

== Taking one test on the head

For $p>=3,q>0$, take a successful head strategy. Its first pure groups have sizes $t_j$ with $R/4<=t_j<=R/2$. Indeed a pattern with $p-1$ pure replies including the first uses $R/2$ words and forces at least $R/4$ of each colour. A pattern with $p$ including the first uses every head label and allows at most $R/2$ of each. All three child heads are saturated. For a pattern starting with a pure time, the two child bounds sum to the parent bound by these size inequalities. For a pattern starting mixed the bound is unchanged.

When $p=q+1$ we can insist on a balanced head split, with $|t_0-t_1|<=1$. Use the alternating first cut of Theorem 4.1 on the head followed by $cal(D)(p-1)$ on its children, each of size at most $R$ in $2p-2$ tests. In particular the child heads are still saturated.

The pure children now need $e_j=R/2-t_j$ free places apiece, with $e_0+e_1=a$. The mixed child has $a$ free places.

#pagebreak()
== Splitting one unit

Let $rho=p/(p+q)$ and $beta=1-rho$. The increments on each new label split as
$ x_i=rho w_i+beta y_i. $
Its pure and mixed baselines are the sums of $binom(p+q-1,j)$ for $j>=p$ and $j>p$ respectively. Pascal’s identity gives both the baseline sum and the coefficients $rho T_*$ and $beta T_*$ of the new layers. The pure parameters are $(p-1,q)$ and the mixed parameters $(p,q-1)$. If a pure child reaches equal parameters, its total support is $R$ and it is covered by $cal(D)(p-1)$.

Suppose $m$ positive entries $x_i$ form a unit, meaning their sum is 1. We can split them with $sum w_i=sum y_i=1$ and both shares integral in the original leaf counts. Write $s=m-1$ and use $s_w,s_y$ for the two new positive counts less one. We can attain
$ s_w<rho m, quad s_y<=floor(beta m)<=floor(s/2), quad s_w+s_y<=s. $ <split>
To prove this set $k=ceil(rho m)-1$. The $k$ smallest sum to at most $rho$, and the $k+1$ largest to at least $rho$. Exchange labels one at a time from the $k$ smallest toward the $k$ largest. If the next exchange would pass $rho$, take the current $k$ plus just enough of the incoming term. If no exchange does, take the $k$ largest and enough of the next one. The remainder goes to mixed. At most one term was split and the target $rho T_*$ was integral. This proves @split.

We will use the same operation on deficits. In a group with $sum(1-x_i)=1$, apply @split to the positive deficits. Since $rho+beta=1$ this gives the correct split for the entries as well. A zero deficit means a full entry, free to be assigned to either pure group. A single deficit of 1 means a zero entry.

#result[
*Bookkeeping.* A pure child needs $R/2+e_j$ appended labels, counting zeros, to reach total support $R$. It thus has room for $R/2$ labels beyond its free places. Mixed uses all labels. Once the two pure lists fit, fill unused positions by labels with zero pure increment. Centre choices for these labels are free, even if their mixed increments are positive.
]

#pagebreak()
== Lemma 6.1. Groups of sum one

Suppose the positive appended entries are partitioned into $a$ units. Write $s_i$ for the size of unit $i$ less one, $b=sum_i s_i$ and $M=max_i s_i$, taking the empty maximum as zero. Each of the following suffices for searchability.
+ $b<=2^q$.
+ $b<=2^(q+1)$ and $M<=3 dot 2^q/4$.
+ $a<=2$ and $M<=2^q$.

When $p=q+1$ and $a=1$, the bound $b<=2^q+1$ also suffices.

*Proof.* Induct on $p+q$, with the bases above. Assign exactly $e_j$ units to each pure group. Apply @split to each unit. The labels with positive pure part follow the unit’s colour. The mixed child inherits the same numbered condition because its new size excesses are at most $floor(s_i/2)$. If $q<=p-2$, the total original excess fits $R/2$ under any of the three conditions. Pure excesses never increase, so both pure lists fit and inherit the condition.

At $q=p-1$ we just need to fit each pure list, since the resulting diagonal has already been proved. Choose a balanced head split. In case 1 the total excess is at most $R/2$. In case 3 use at most one unit per colour.

In case 2 order the units by decreasing $s_i$ and alternate the groups, starting with the larger quota. By interlacing, the sum of the $s_i$ in either is at most $(b+M)/2<=11R/16$. Each $e_j<=R/4$. Thus by @split the pure excess in any nonempty group is strictly less than
$ p/(2p-1) dot (15R)/16. $
For $p>=8$ this is at most $R/2$. For $p=3,4,5,6,7$ the amounts above $R/2$ are respectively $1/2,4/7,2/3,8/11,8/13$, all below 1. The pure excess is an integer, so it fits.

In the additional case with one unit, the mixed excess is at most $2^(q-1)$, and the pure excess is strictly below $rho(2^q+2)<=2^q$ for $p>=3$. This proves the lemma. $square$

// deficits
#pagebreak()
== Lemma 6.2. Groups of deficit one

Start at $(p_0,p_0-1)$ with $a$ free places. Suppose the appended entries are zeros, ones and disjoint groups in each of which the deficits $1-x_i$ sum to 1. A group of size $s+1$ uses $s$ free places. Call $s$ its cost.

#result[
The extended list is searchable if every group has cost at most $ceil(a/2)$. With just one group of cost at most $a$, it suffices instead that at most $ceil(a/2)+1$ of its deficits together reach $rho=p_0/(2p_0-1)$.
]

*Proof of the first assertion.* Discard zeros from the list of groups and treat full entries separately. If a group contains a zero, the remaining entries in it were full. Apply @split within each group to the deficits. The cost in pure does not grow and the mixed cost is at most half. Entries with zero deficit in a child can be used as full entries there. Zero entries can be ignored until padding.

After $j$ pure and $k$ mixed steps on a branch that has not reached equal parameters, $j<=k$. On any such branch still carrying groups, the number $F$ of free places satisfies $F>=a/2^j$, and the total cost is at most $a/2^k$. In fact whenever $j<k$ the cost fits the larger of the next two pure quotas, so we can place all pure groups there, filling the rest with full entries. This proves the bounds inductively, since a pure step from $j=k$ reaches the earlier diagonal. The extra label for each group fits by the bookkeeping rule, since nontrivial groups are no more numerous than their total cost and $F<=R/2$ at the current node.

When $j=k$ we have $p=q+1$. Choose a balanced head split. The maximum cost fits the larger quota since
$ floor(ceil(a/2)/2^k)<=ceil(F/2). $
As $p>=3$ we have $rho<=2/3$ at this node. An upper bound on the next pure cost for a group of cost $s$ is
$ g(s)=ceil(2(s+1)/3)-1<=s, quad s-g(s)>=floor(s/3). $
If there is only one group we are done. Otherwise order the original costs decreasingly and write $s$ for the second largest. The slack in the two quotas together after reserving all the upper bounds is at least $2 floor(s/3)>=g(s)-1$, by considering the two largest costs.

#pagebreak()
Put the largest group on the larger side and take the others in order, placing each on any side where its upper bound fits. If the next bound $w$ did not fit, at most $2w-2$ places would remain. But we still need $w$ and the slack is at least $w-1$, a contradiction. This fits both pure lists, which are solved by the earlier diagonal. The mixed list continues by the same argument.

== Proof for one larger group

Let the group have $m=s+1$ positive deficits. Put $l=ceil(a/2)+1$. We can arrange the first split with pure cost at most $l-1$ and mixed cost at most $floor(a/2)$. If $m<=l$ the usual split suffices. Otherwise take the $l-1$ smallest deficits. If their sum already exceeds $rho$, then $(l-1)/m>rho$ and @split again suffices. If their sum is at most $rho$, exchange them toward the $l-1$ largest, as in the proof of @split. The $l$ largest have enough mass by hypothesis. Take the $l-1$ current terms and enough of one more. The mixed support is at most $m-l+1<=floor(a/2)+1$.

Use the larger quota in the first balanced pure split. After the first mixed step, whenever $j<k$ the previous total-cost argument still applies. When $j=k>0$ is first reached or reached again, the immediately preceding step was pure. Otherwise equal parameters would already have been reached earlier. At the preceding node $p=q+2$, and its cost was at most $floor(a/2^k)<=F$ for the present integer quota $F$. If the present node has $p>=3$, that preceding node had $q>=2$, so its pure proportion was at most $2/3$. Hence the cost entering the present node is at most $g(F)$. The next pure cost is strictly less than
$ 3/5(g(F)+1) < 2/5 F+1 <= ceil(F/2)+1. $
It fits the larger quota by integrality. This completes the proof. $square$

== A version starting after one mixed reply

At $(p_0,p_0-2)$ with $a$ free places and just one group of cost at most $a/2$, start the same count at $j=0,k=1$. It has exactly the two bounds on $F$ and on cost used above. The immediately preceding pure step argument applies each time $j=k$ is reached. This version will be used in §12.

// headflow
#pagebreak()
= 7. Giving the mixed branch a saturated head

Return to the outer $p,h,r,R$. Take a head of length $h<=m<=R$ with $z_i>=1$ on it. Alternate its colours starting from 0, with counts $m_0=ceil(m/2)$ and $m_1=floor(m/2)$. Set $a_j=h-m_j$ and $a=a_0+a_1=R-m$.

Give the mixed branch a unit on each head label, the full $G$ allocation of total $W$ on this head, and increments of total $a$ on the tail. Its head, including the baseline $u'$, is then saturated and searchable by the induction hypothesis. The $R+a$ tail labels will receive increments between 0 and 1 as in §6. In each pure colour use $h+a_j$ tail labels to reach $R$ labels altogether. Write $P_j$ for the pure tail amounts and $P=P_0+P_1$. On the head set $X_i=z_i-1$. Then
$ X[m]=3W-P, quad P=a+H(m)-z[m]. $ <Ptotal>
Once a tail allocation is specified, we must route the remaining demand $X$ to the three $G$ layers, meaning one copy of the whole family in each branch.

== Pure tail entries at most one

Suppose first that no individual pure tail amount exceeds 1. For a subset $I$ of the head write $k,l$ for its counts in colours $0,1$, and $i=k+l$. The necessary and sufficient cut condition becomes
$ X(I)<=min(G(k),W-P_0)+min(G(l),W-P_1)+G(i). $ <simple>
Indeed up to $h$ each extra pure label increases the rank by at least 1. For combined counts at least $h$ use the total bound. Both alternatives are attained as bounds by taking none or all of the tail labels of a colour. This argument is just the layer cut test of §1 on the whole network, with the pure tail demands fixed.

The inequality without either total cap holds by @alt. When $P<=h$, using both caps works as well. For $i>=h$ use @Ptotal, and for $i<h$ use $2W-G(k)-G(l)>=2h-i>=P$.

With only the cap of colour $j$ used, the requirement is $P_j<=C_j$ where, writing $l$ now for the other colour count,
$ C_j=min_I C_j(I), quad C_j(I)=W+G(l)+G(i)-X(I). $ <single>

#pagebreak()
== Joint and individual capacity bounds

Whenever the inequality with both caps holds, $C_0+C_1>=P$. Take minimizing sets for the two single caps. On their union use both caps and on their intersection neither. The two opposite-colour terms cover the two pure terms of the intersection by monotonicity. Concavity gives
$ G(|I|)+G(|J|)>=G(|I union J|)+G(|I inter J|). $
Adding proves the claim. This union and intersection argument will also be used for other capped ranks.

For $P<=h$ we have
$ 2C_0>=P-1, quad 2C_1>=P. $ <capacity>
Indeed $C_j(I)>=W-G(k)$ where $k$ is the count in colour $j$. This suffices for $k<=r$. For $k>r$ the sum of omitted $X$ in the other colour is at least half the total past $t=2l+1-j$. The list is decreasing and nonnegative. If $t>m$ take that remaining total to be zero. Bounding the prefix by $H(t)-t$ gives
$ 2C_j(I)-P>= 2G(i)-W-G(t)-(1-j)g_(l+1). $ <oneside>
Here one can extend the prefix bound up to $R$ by zeros. If $t>m$ with $t>R$, necessarily $l=h,i>=h$ and the total alone suffices. The identity follows by expanding @rankH and @Ptotal.

For $l>=r$ we have $G(i)=W$ and $g_(l+1)<=1$. For $l<r$ use $2(W-G(i))<=h-2l-2$. If $j=1$ we have $W-G(2l)>=h-2l$. If $j=0$ use @slope with $g_(l+1)=1+q_(l+1)$. These estimates give @capacity.

== The common rounding step

After fixing colours and groups, place all actual pure labels under their $G$ layers. In mixed, use the head $G$ layers and a fixed unit at each head label. Give each group of sum one a node of capacity 1, and each group of size $s+1$ with deficit one a node of capacity $s$, both with individual bounds 1. Treat fixed zeros and ones separately. The capacities total the demand. A real solution therefore gives an integral one in original units, preserving all group totals and individual bounds. If a particular subset of a deficit group must carry at least $rho$ of deficit, insert an intermediate node with capacity equal to its size minus $rho$. This is integral after scaling since $A rho=binom(2p-2,p-1)$ for the first split.

// light
#pagebreak()
== Fewer than $R$ entries above one

Let $m=|{i:z_i>1}|<R$ and $a=R-m>=1$. We have $m>=h$, because
$ H(m)-m>=z[m]-m=3W+R-Lambda>3W-h=H(h)-h $
and $H(x)-x$ increases on $[0,h]$. All tail entries are at most 1. Their total $L$ satisfies
$ 2a=H(2R)-H(m)<=L=Lambda-m<h+a. $
So $a<=P=L-a<h$. Alternate the tail separately, starting from colour 1. This yields the required tail counts, including for odd $m$. With $L_j$ the tail totals we have $0<=L_1-L_0<=1$.

Choose $P_0=min(C_0,P/2)$ and $P_1=P-P_0$. These meet the head constraints by @capacity and $C_0+C_1>=P$. The desired mixed totals $Y_j=L_j-P_j$ therefore satisfy
$ (a-1)/2<=Y_j<=(a+1)/2, quad Y_0+Y_1=a. $
Both the pure and mixed requests are nonnegative.

== Dividing the tail when $a>=2$

Form $a$ groups. Distribute each colour in decreasing order cyclically, using opposite group orders for the two colours. Within each colour the group sums decrease in its chosen order, with spread at most 1 by interlacing. Hence the combined sums have spread at most 1 too. Their mean is at least 2, so each can supply 1.

In either colour cap its group sums at 1. Their sum is still at least $Y_j$. Otherwise let $k$ be the number of sums above 1. Then $1<=k<(a+1)/2$, so $k<=a/2$. Every excess is at most the smallest group sum by the spread bound. Their total is at most the sum of the $a-k$ uncapped entries. But that sum is strictly less than $(a+1)/2-k<=(a-1)/2<=P_j$, contradicting that the loss from capping exceeded $L_j-Y_j=P_j$.

Each group can thus contribute exactly 1, with the individual contributions in colour 0 ranging over an interval. The two capped-sum bounds say exactly that the sum of these intervals contains $Y_0$. Put any such allocation in mixed and the rest in pure. After the joint rounding step, the mixed increments are $a$ units as in Lemma 6.1.

// endpoint
#pagebreak()
== Sizes of the units

Opposite orders ensure that each group contains at most $ceil((2h+a)/a)$ labels. Indeed each colour contributes full cycles followed by one partial cycle, and the two remainders start at opposite ends. The sum of the size excesses is at most $2h$. For $a>=3$ the largest is at most $ceil(2h/a)<=3h/4$ since $h>=128$. Use case 2 of Lemma 6.1 with $q=p-1$. At $a=2$ use case 3.

If $a=1$, take the required $Y_j$ from each colour in decreasing order until satisfied. This uses at most $h+2$ labels. Colour 1 has $h+1$ labels with sum $L_1>=1$, interlaced with $h$ in colour 0. If both colours contribute and at least $h+3$ labels are needed, remove the last one used in each colour. The two prefixes left have at least $h+1$ labels and together dominate the colour-1 list by interlacing. Yet their mass is less than $Y_0+Y_1=1$. If just one colour contributes the bound is immediate. We can now use the additional case of Lemma 6.1. This settles all lists with fewer than $R$ entries above 1.

== Exactly $R$ entries above one

Here $1<z_R<2$ by §5 and $b=0$. Let $sigma=2-z_R$, $lambda=z_(R+1)<=1$. We have $D=L<h$, $Omega=0$ and $sum_(i<=R)d_i=L-Delta$ by @slack. Put
$ v=sum_(i<=R, "even") d_i-sum_(i<=R, "odd") d_i, quad
 l=sum_(i>R, "odd") z_i-sum_(i>R, "even") z_i. $
Then $0<=v<=sigma$ and $0<=l<=lambda$. The odd first-half deficit sum is at most $L/2$, so $J_0<=D_0$. Write
$ M=sum_(i<=R, "even") min(d_i,z_(bar(i)))>=min(sigma,lambda). $
A failure $J_1>D_1$ entails
$ v+l>Delta+2M. $ <evenfail>
We need to treat only this failure or the exceptional cut @endcase. In particular the exception, when used, comes with the full conditions derived there, including $E<1$.

#pagebreak()
== If $lambda<=sigma$

First $L<=h-2$. In @evenfail we have $M<1$. The even first-half deficits and the corresponding odd tail values are similarly ordered. Their minima dominate their products, so Chebyshev’s sum inequality gives
$ M>=1/h (sum_(i<=R,"even") d_i)(sum_(i>R,"odd") z_i)>(L-1)L/(4h) $
if $L>1$, using the failure $J_1>D_1$. This rules out $L>h-2$. In the exception @endcase we have $lambda<sigma-(1-c)<=c$. Here $E$ contains the odd tail sum minus at most $r-1$ terms. Hence
$ 1>E>=L/2-(r-1)lambda, $
which gives the same conclusion since $(h-2)(1-c)>=2$.

Take $m=R-1$. Its pure tail total must be $P=L+1-sigma<h$. Put label $R$ in colour 1. Alternate the $R$ low labels starting from colour 0, with totals $L_0>=L_1$. Use @capacity to get
$ C_0>=(L-sigma)/2>=L_0-sigma. $
We also have $C_1>=L_1+1-sigma$. For colour-1 count $k<=r$ use $C_1(I)>=h/2>=L/2+1-sigma$. Otherwise, if the opposite count is $h$, the total gives $C_1(I)>=P$. For opposite count $l<h$ the alternating estimate @oneside gains $1-sigma$ on its right side. Indeed the suffix of the head after $2l$ has an unmatched final odd entry $X_(R-1)>=1-sigma$. This gives $C_1(I)>=(P+1-sigma)/2$ as needed.

Since $C_0+C_1>=P$ we can choose
$ max(0,L_0-sigma,P-C_1)<=P_0<=min(L_0,C_0). $
Put $eta=L_0-P_0$. Give the mixed tail $1-eta$ on label $R$ and $eta$ in total on the $h$ low labels of colour 0. The pure remainder on label $R$ is $1-sigma+eta<=1$. The two pure totals are $P_0,P-P_0$, so @simple applies. After rounding, the mixed tail is a single unit on at most $h+1$ labels. Case 1 of Lemma 6.1 finishes the construction.

#pagebreak()
== If $lambda>sigma$

Only @evenfail is possible. Since $M>=sigma$ and $v<=sigma$ we have $l>Delta+sigma$, so $Delta<1-sigma$. Let $m=T$ and $a=R-m$. By @slack, $m>=h$. We must have $a>=3$, since the deficit at position $R$ is fully covered by its mate and a positive even deficit before $R$ is required to make $J_1>D_1$.

The following special case of the head bounds in §8 will be useful. With $m=T>=h$ and $Delta<=1$ we can choose pure tail totals
$ P_j=a_j+s_j, quad 0<=s_0<=s_1, quad s_0+s_1=Delta, $
allowing total excess above 1 of at most $s_0$ in colour 0 and none in colour 1. To see this using the notation of §8, take $s_0=max(0,Delta-B_1)$ and $s_1=Delta-s_0$, with $f_0=s_0,f_1=0$. The bounds $B_0+B_1>=Delta$ and $B_1>=Delta/2$ and case 1 there give the assertion. The proof of those bounds is independent of this application.

Colour the $a$ labels between $m+1$ and $R$ in decreasing order of deficit $d_i$, alternating from 1, with deficit sums $V_1,V_0$. Assign the $R$ low labels in decreasing order of value alternately from 1, with sums $L_1,L_0$. This gives the correct counts. Define
$ eta=V_0+s_0-L_0=L_1-V_1-s_1. $
Then $0<eta<=lambda/2$ since $0<=V_1-V_0+s_1-s_0<=sigma+Delta<l$.

Give mixed a unit on each of the $a$ labels except for reductions $e_i$ of total $eta$ on those of colour 0. Give mixed $eta$ on the first low label. Use $e_i<=d_i$ until exhausted. If necessary put the remaining $eta-V_0<=s_0$ on one of these reductions. It stays below 1 because $sigma+Delta<1$. The pure totals are exactly those prescribed and the pure excess is within its allowance.

The mixed increments on the $a_0$ high labels of colour 0 and the first low label have deficits summing to one. The other positive increments are ones. Apply the joint rounding step and Lemma 6.2, since $a_0=floor(a/2)$. This completes the case $b=0$.

// excess
#pagebreak()
= 8. Pure tail entries exceeding one

We now allow a controlled excess above 1 in the pure tail. In §7’s construction assume $T<=m$, $h<=m<=R$, and all head entries satisfy $z_i>=1$. In our applications $T<R$, and all positive $u_i$ are in the head. Write
$ D_j^h=sum_(i<=m, i in j) d_i, quad F=D_0^h+D_1^h, quad Gamma=Delta+F. $
Here $i in j$ denotes membership in colour $j$. The signed demand $v_i=z_i-2$ on the head has sum $K_0-Gamma$, and the positive part $u_i$ has sum $K_0-Delta$. By @Ptotal, $P=a+Gamma$.

Let $epsilon=m mod 2$, $q=epsilon+D_1^h-D_0^h$. Then $q in [0,1]$ by interlacing the nondecreasing deficits. Write
$ P_j=a_j+s_j, quad s_0=D_0^h+(Delta-x)/2, quad s_1=D_1^h+(Delta+x)/2. $ <quota>
Thus $P_1-P_0=q+x$. Suppose actual pure tail entries of colour $j$ have total excess above 1 at most $f_j$, with $s_j>=D_j^h+f_j$. Excess always means the sum of individual positive parts. A bound on each excess separately will be specified as well.

== The available bounds

For a head subset $I$ let $k$ be its count in colour $j$, $l$ the opposite count, $i=k+l$. Define
$ B_j(I)=V+Q(l)+G(i)-u(I), quad B_j=min_(I:k>=r) B_j(I). $
By @alt applied on the first $T$ and monotonicity,
$ u(I)<=Q(k)+Q(l)+G(i). $ <ubound>
Thus $B_j>=0$. For minimizers in the two colours their union has both counts at least $r$ and size at least $h$. Use the whole positive total on the union and @ubound on the intersection. The argument of §7 gives $B_0+B_1>=Delta$.

If $k,l>=r$, then $B_j(I)>=Delta$. For $k>=r$ and $l<r$ the omitted opposite colour has at least half the positive mass beyond $2l+1-j$, as in @oneside. Since $u[s]<=K(s)$, with $alpha=1-j$ this gives
$ 2B_j(I)-Delta>=W-G(2l+alpha)-alpha q_(l+1)-2(W-G(i)). $ <Bside>

#pagebreak()
== Consequences for the two colours

Since $k>=r$, $W-G(i)=(h-i)_+$. For colour 1 the right side of @Bside is at least $2min(k-r,r-l)$. For colour 0 use @slope to get at least $-1-c$ when $k=r$, and at least $2min(k-r-1,r-l-1)$ when $k>=r+1$. In particular
$ 2B_1>=Delta, quad 2B_0>=Delta-1-c, quad B_0+B_1>=Delta. $ <Bs>

== Testing every cut

After giving mixed its fixed unit on each head label, subtract one more unit per selected head label from both sides of the cut inequality. The demand is now $v(I)$. The mixed term is $G(i)$. From the pure term in colour $j$ with head count $k$ we must also subtract the demand on the selected tail labels.

Assume throughout this section that
$ Gamma<=3h/4, quad m_j-r>=D_j^h, quad 0<=f_j<=B_j, quad s_j>=D_j^h+f_j. $ <basic>
Thus $f_0+f_1<=Delta$. Require $f_0<=c$ and $f_1<2c$, with every individual excess at most $c$. Put $eta_0=0$. If $f_1<=c$ put $eta_1=0$. If $f_1>c$ take $eta_1=1$ and require
$ f_1<=Delta-1-B_0, quad f_0+f_1<=Delta-1, $
$ m_0-r-D_0^h+(s_1-D_1^h-f_1)>=1. $ <special>
In use we can decrease an allowance to the actual upper bound if it is smaller.

For colour $j$ the residual pure rank is bounded below by the minimum of
$ Q(k), quad V+m_j-k-s_j, quad V-f_j "  when  " k>=r-eta_j. $ <three>
Indeed, at combined count at least $h$ use the whole tail amount $P_j$. Otherwise, for $t$ selected tail labels their contribution above 1 costs at most $min(t c,f_j)$. If $k<r-eta_j$, the gain $Q(k+t)-Q(k)$ covers this, since $Q$ gains at least $c$ per label up to $r$. For $k>=r-eta_j$ use $Q(k)$ if $t=0$, and otherwise $V-f_j$ since the count reaches $r$.

We call these three bounds the original, total and excess bounds, respectively. We must check all pairs of applicable bounds in the two colours.

#pagebreak()
== All combinations except one total with one original

Two original bounds follow from @ubound and $v(I)<=u(I)$. For a single excess bound and an original bound, $B_j(I)>=f_j$ suffices. This holds whenever $k>=r$. If $j=1,k=r-1$ and $eta_1=1$, take union and intersection with a minimizer of $B_0$. The union has size at least $h-1$, so $G$ there is at least $W-1$. The same calculation as for @Bs gives $B_1(I)+B_0>=Delta-1$. Apply the first special condition. Two excess bounds follow from the positive total and $f_0+f_1<=Delta$, with the stronger $Delta-1$ bound when the union count can be $h-1$.

For the total bound in colour $j$ and the excess bound opposite we need
$ s_j+f_(1-j)<= G(i)+2V-v(I)+m_j-k. $ <crosscaps>
If $i>=h$ the right side is at least $Gamma-D_(1-j)^h$. Indeed the omitted deficits in colour $j$ are at most the number $m_j-k$ and the others at most $D_(1-j)^h$. Use @basic.

If $r<=i<h$ use $v(I)<=K_0-Delta$ to get the lower bound $Delta+m_j+l-h$. Since $l>=r-eta_(1-j)$, this is at least $Delta+D_j^h$ unless $j=0,l=r-1,eta_1=1$. In that case @special gives exactly the missing margin,
$ Delta+m_0-r-1 >= Gamma-s_1+f_1=s_0+f_1. $
If $i<r$ we must have $k=0,l=r-1$. Then @ubound gives a lower bound $V+m_j>= (1+c)r>3h/4$ on the right of @crosscaps. This suffices.

Two total bounds require $Gamma<=G(i)+2V-v(I)+m-i$. For $i>=h$ use the signed total and at most $m-i$ omitted deficit. For $r<=i<h$ the right side is at least $Delta+m-h>=Gamma$ by @basic. For $i<r$ use @ubound, giving the lower bound
$ m-i+(V-Q(k))+(V-Q(l))>=m-i+c(h-i)>=(1+c)r. $
This finishes the joint comparisons.

// singlecost
#pagebreak()
== One total bound with one original bound

This combination requires $s_j<=c_j(I)$ for every $I$, where
$ c_j(I)=V+Q(l)+G(i)-v(I)+m_j-k. $
The following two estimates will handle all choices of the quotas.

For $k>=r$ we have
$ c_j(I)>=D_j^h+B_j(I)+sum_("omitted in " j)(1-d_i). $ <largek>
Indeed the selected deficits in both colours contribute to $u(I)-v(I)$, and $m_j-k$ counts the omissions in colour $j$.

For $r/2<k<=r$ we claim
$ 2c_j(I)-Delta>=2(m_j-r)-(1-j)(1+c). $ <medk>
Apply the two-prefix estimate of §2 to $u$, with prefix bound $K$ and ranks $Q,Q,G$ as in @ubound. The prefix index associated with $k$ is at least $t=2k-1+j$. Its slack is at least $Delta-K_0+K(t)$ since the total positive mass is $K_0-Delta$. This yields
$ 2c_j(I)>=2(V-Q(k))+2(m_j-k)+Delta-K_0+K(t). $
Here $K_0-K(2k)=h-2k+2(V-Q(k))$ and $K(2k)-K(2k-1)=1+c$ for these $k$, proving @medk.

For $k<=r/2$ use the elementary estimate
$ c_j(I)>=m_j-k+V-Q(k)>=(1+c)r/2>3h/8+2. $ <tinyk>
At all counts one also has $c_j(I)>=m_j-k+V-Q(k)$ by @ubound.

#result[
*How to apply the estimates.* Choose $s_j$ and $f_j$ satisfying @basic and the individual and special conditions on the preceding pages. It suffices to verify $s_j<=c_j(I)$ for each colour. Then every cut holds and a real allocation exists. Use the common rounding step of §7 after specifying the tail groups.
]

#pagebreak()
== Four sufficient choices

These alternatives will be cited by number. The excess conditions are still imposed separately. In each alternative $s_j<=3h/8+2$ since $Gamma<=3h/4$ and $|s_1-s_0|<=3$.

*1. $m=T$, $Delta<=1$ and $s_j<=B_j$.* For $k<r$ use $m_j-k>=1$, and for $k>=r$ use @largek. When $m$ is odd it is enough for colour 0 that $s_0<=Delta/2$. At $k=r$ use @medk with $m_0>=r+1$. At $k>r$ use @largek and @Bside if $l<r$, and $B_0(I)>=Delta$ otherwise.

*2. $m=T>=h+2$ and $0<=x<=min(2,Delta)$.* Here $D_j^h=0$. For $k<=r$ use @tinyk and @medk with $m_j-r>=1$. For $k>r$ and $l<r$ the bounds on @Bside give $2B_0(I)>=Delta$ and $2B_1(I)>=Delta+2$. For $l>=r$ use $B_j(I)>=Delta$. Apply @largek.

*3. $m=T>=h+3$ odd, $-1<=x<0$ and $-x<=Delta-2c$.* Colour 1 needs only $Delta/2$. For colour 0 and $k<=r$ use @tinyk and @medk with $m_0>=r+2$. At $k=r+1$ gain at least 1 from the omitted labels in @largek since all head deficits vanish. At $k>=r+2$ and $l<=r-2$ gain at least 1 from @Bside after division by two. If $l=r-1$ then $G(i)=W$ and the total gives $B_0(I)>=Delta-c>=s_0$. For $l>=r$ use the full total as before.

*4. Even $m$, $0<=x<=min(2,Delta)$ and the margin below.* Set $Y=P_1-P_0=q+x$ and require
$ m-h-F>=max(1+c-Y,Y). $ <margin>
Here $2s_0=Delta+F-Y$ and $2s_1=Delta+F+Y$. For $k<=r$ the condition makes @medk sufficient together with @tinyk. For $k>r$ use @largek, retaining the $D_j^h$ term, and the same bounds as in case 2.

This proves every head assertion used in §7 and will give the head estimates for the less balanced lists in §§11–12.

// columns
#pagebreak()
= 9. A cyclic allocation of the tail

In this section $b>=2$ and $b+2<=a<=h$. After the head there are $a+b$ high labels of value $2-d_i$, with $0<=d_i<=1$, and $2h-b$ low labels of values in $[0,1]$ with total $L$. Renumber the high deficits in decreasing order as $delta_1,...,delta_(a+b)$, so $A_0=sum_(i=1)^b delta_i$. The low entries will be entirely pure. On the high labels write
$ "mixed increment"=1-e_i, quad "pure amount"=1-d_i+e_i. $
We need $b$ groups, each with $sum e_i=1$ and at most $ceil(a/2)+1$ members. This is precisely the first alternative of Lemma 6.2.

== Quotas and reference sums

The given pure totals are $P_0,P_1$. Let $f_j>=0$ be reference amounts of excess, $E=f_0+f_1$, and set
$ P'_j=P_j-f_j, quad p'=P'_1-P'_0, quad N=(a+b) mod 2. $
Use a number $C_*$ defined by
$ sum_i delta_i=b+C_*-E, quad P'_0+P'_1=a+b+L-C_*. $
The second equality is total conservation. The usual hypotheses are
$ C_*>=A_0+L, quad 0<=p'<=1, quad |p'-N|<=C_*, quad 0<=E<=1. $ <usual>
Two variations will be specified below. The case $E=0$ suffices for §10.

Cycle through $2b$ columns, placing the successive deficits in order. Write
$ t_i^0=sum_(j>=0)delta_(i+2b j), quad t_i=t_i^0+E/(2b) quad (1<=i<=2b), $
padding by zeros in the sums only. The reference sums $t_i$ decrease and sum to $b+C_*$. Write $A'$ for the colour of odd columns and $B'$ for the other. Their difference of raw sums, $v$, lies in $[0,1]$ by interlacing, and is unchanged on adding the reference amounts. Pair column $i$ with $2b+1-i$, for $1<=i<=b$, forming one group per pair. Each pair contains one column of each colour.

#pagebreak()
== Which splits are possible?

For $C_*>=A_0$ we have
$ t_b+t_(2b)>= (sum_(i>b)delta_i+E)/b>=1, quad
  sum_(i=b+1)^(2b)t_i >= (sum_(i>b)delta_i+E)/2>=b/2. $ <columnbound>
For the first inequality charge the block of $b$ items after each multiple of $b$ to that multiple. For the second take the earlier of successive pairs of blocks of length $b$ after the first block. Thus $t_(b+1)>=1/2$, and every pair has reference sum at least 1. Each group has at most $ceil((a+b)/b)$ actual labels, since the final incomplete cycle fills from one end.

For the moment work with reference capacities. Split each pair’s unit between its two columns, using at most $min(t_i,1)$ in column $i$. Let $chi_A,chi_B$ be the sums of $(t_i-1)_+$ over odd and even columns and let
$ R_c=C_*-chi_A-chi_B. $
Assign low labels alternately in decreasing order, writing $L_A,L_B$ for their totals and $l=|L_A-L_B|<=min(1,L)$. Define
$ theta=N+L_A-L_B-(P'_A-P'_B). $ <theta>
Here a subscript $A$ or $B$ refers to the colour $A'$ or $B'$, whose names 0 and 1 we will choose.

We seek reference totals $(b+v-theta)/2$ and $(b-v+theta)/2$ from odd and even columns. A split exists exactly when
$ 2chi_A-C_*<=theta<=C_*-2chi_B. $ <interval>
Indeed the totals sum to $b$, and the possible shares for the odd column in each pair form an interval. The two ends of their sum say exactly that neither total exceeds its own clipped capacity. Those capacities are $(b+C_*+v)/2-chi_A$ and $(b+C_*-v)/2-chi_B$. The interval in @interval has radius $R_c$.

== Length of the interval

If $t_b>1$, then $R_c>=1$. The first $b$ columns contribute $b$ after clipping, and the last $b$ at least $min(1,b/2)=1$. Otherwise all clipping occurs in the first $b$ columns and $t_i-delta_i<=t_(2b)<=1$ by interlacing. Hence $chi_A+chi_B<=A_0$. Under @usual this proves $R_c>=min(1,L)$.

// orient
#pagebreak()
== Location of the interval

When $C_*>=A_0$, @interval contains $[0,min(1,C_*)]$. To check its left end, suppose $t_1>=1$, the other case being immediate. The odd clipped sum is at least $(b+1)/2$. Set aside column 1 and pair the remaining odd indices from opposite ends. Each pair has an index at most $b$, so its clipped sum is at least 1 by @columnbound. A possible middle index $b+1$ has at least $1/2$. Since the unclipped difference $v$ is at most 1, we get $2chi_A<=C_*$.

For the right end, if $t_2<=1$ then $chi_B=0$. Otherwise $R_c>=1$. This was shown already if $t_b>1$. For $t_b<=1$ put $x=t_(2b)$. If $x>=1/2$ use the two clipped columns and the remaining $2b-2$ columns of at least $1/2$. If $x<1/2$, each clipped column saves at least $1-x$ in the bound by the first $b$ deficits, since $t_i-delta_i<=x$. Thus $A_0-chi_A-chi_B>=2(1-x)>1$. Now $C_*-2chi_B>=R_c$ since $chi_A>=chi_B$.

== Orienting the colours under the usual hypotheses

The required numbers of tail labels are $h+floor(a/2)$ and $h+ceil(a/2)$ in colours 0 and 1 respectively. There are $a+b$ high labels and $2h-b$ low labels.

- If $N=0$, give the larger low sum to colour 1. The high counts are equal. Name the high colours to make $theta=|p'-l|<=min(1,C_*)$.
- If $N=1$ and $b$ is even, the odd columns must be colour 1. The low counts are equal. Choose between $theta=1-p'+-l$. The middle value $1-p'$ is in @interval and $l<=R_c$, so one choice works.
- If $N=1$ and $b$ is odd, the larger high and low counts go to opposite colours. Choose between $theta=1-l+-p'$. For $R_c>=1$ the same argument works about $1-l$. Otherwise try $theta=1-l-p'$, which lies in $[-L,min(1,C_*)]$. It fails only if $2chi_A>C_*-L>=A_0$.

In the final exception only column 1 can be clipped, since $t_2>1$ would imply $R_c>=1$. We correct it inside one colour.

#pagebreak()
== A transfer inside the odd columns

Here $b>=3$ is odd, $2(t_1-1)>A_0$ and $R_c<1$. Put $x=t_(2b)$. Since $t_1<=delta_1+x$ and $A_0>=delta_1$, we get
$ t_1-1>1-x, quad x>1/2, quad 0<D'=t_1-1-A_0/2<=x-1/2. $
After clipping, the total is at least $1+(2b-1)x$. Thus $1>R_c>=1/2+(2b-1)(x-1/2)$, giving $x<3/5$ and $D'<1/10$.

In column 1 the actual mass after the first label exceeds
$ 1-x-E/(2b)>2/5-1/6>1/5. $
Each of these later deficits is at most
$ delta_b <= (A_0-delta_1)/(b-1)<(2x-1)/(b-1)<=1/10. $
Transfer the largest of these later terms into column 3 up to and including the first time their sum reaches $D'$. By averaging this uses at most half their number rounded up. The amount moved is less than $1/5$. Column 1 stays above 1. Column 3 stays below 1, since $t_3<3/4$ follows from clipped total below $b+1$, column 1 clipped and all columns above $1/2$.

Thus every paired sum is still at least 1 in the reference scale. The odd colour, its count and its raw total are unchanged. The loss $chi_A$ drops by at least $D'$, giving $2chi_A<=A_0<=C_*-L$. Now @interval holds for $theta=1-l-p'$.

The receiving group’s size less one is at most
$ ceil(a/b)+ceil(floor((a+b-1)/(2b))/2)<=ceil(a/2). $ <size>
Indeed the left side decreases weakly with $b$, so take $b=3$. For $a=5,...,16$ its values are $3,3,4,4,4,5,5,5,6,6,6,8$, respectively. Adding 12 to $a$ raises the two sides by 5 and 6. All other groups still fit.

#small[This is the only column transfer in the construction. It never moves the first label in a column.]

#pagebreak()
== Two variants of the orientation rule

The following variants do not require all of @usual. In each we retain $0<=p'<=1$, allow $0<=E<=5/4$, and do not transfer.

+ When $N=0$ it suffices that $C_*>=A_0$ and $|p'-l|<=min(1,C_*)$. Use the first orientation. The interval inclusion proved above did not need $L$.
+ When $N=1$ and $b$ is odd, take the odd columns in colour 1 if $C_*>=A_0$ and $0<=1-l-p'<=min(1,C_*)$. This gives $theta=1-l-p'$. Even if $C_*<A_0$, the same choice works for $0<=theta<=1$ provided $t_b>1$ and $t_(2b)>=1/b$. In fact the first $b$ clipped sums are 1, so the odd clipped sum is at least $(b+1)/2$ and the combined clipped sum at least $b+1$. As before these imply @interval contains $[0,1]$. Each pair has reference sum at least 1.

== Returning to the actual amounts

Let $e_A,e_B$ denote the required sums of mixed deficits in the two colours. They are their prescribed pure totals less their low sums and less the sums of $1-d_i$ among their high labels. Thus
$ e_A+e_B=b, quad e_A-e_B=v-theta+f_A-f_B. $ <esums>
Require $|v-theta+f_A-f_B|<=b$, so that both requests lie in $[0,b]$.

Let $L_j^e$ be the sum in colour $j$ of $min(1,t_i^0)$, and let $chi_j^0$ be the corresponding loss to clipping. The sum of the shortages on pairs is
$ M=sum_(i=1)^b (1-t_i^0-t_(2b+1-i)^0)_+<=E. $
Each shortage is at most $E/b$ since every reference pair has sum at least 1, also after a transfer. Equations @interval and @esums yield
$ e_A-L_A^e=f_A+chi_A^0-(C_*+theta)/2<=f_A, $
$ e_B-L_B^e=f_B+chi_B^0-(C_*-theta)/2<=f_B. $ <eraw>
These estimates will usually suffice with excess allowances $f_j$ in the two colours. In one application we will use a smaller actual allowance.

// actual
#pagebreak()
== Lemma 9.1. Realizing the prescribed split

Suppose each reference pair has sum at least 1, each column is nonempty, and the requests in @esums are in $[0,b]$. Given nonnegative allowances $w_A,w_B$ with
$ w_A+w_B>=M, quad e_A-L_A^e<=w_A, quad e_B-L_B^e<=w_B, $ <realize>
one can meet both requests and keep the total pure excess above 1 in either colour within its allowance.

*Proof.* For one pair of columns let $alpha,beta$ be their clipped raw sums in colours $A',B'$. Giving $x$ of the unit to the first column and $1-x$ to the other for $x in [0,1]$ costs
$ (x-alpha)_+ quad "and" quad (1-beta-x)_+ $
respectively. Indeed, to realize a column amount distribute it among actual labels, first using the deficits $d_i$ as capacities. Any further amount gives pure excess of the same size. Each label permits $e_i<=1$ and a column amount is at most 1, so there is enough room.

If $alpha+beta>=1$, the interval $[1-beta,alpha]$ incurs no cost. Otherwise $[alpha,1-beta]$ divides the fixed shortage between the two colours. For the deficient pairs together the cost paid by $A'$ can range from $max(0,M-w_B)$ to $min(M,w_A)$. Combining with the cost-free intervals covers every request between
$ b-L_B^e-min(M,w_B) quad "and" quad L_A^e+min(M,w_A). $
To exceed the latter, @realize forces $w_A>M$. Take all upper endpoints, so the total costs are $M,0$. Increase the shares of $A'$ as needed up to 1 per column, at unit cost in that colour alone. This reaches every larger admissible request. The lower end follows by interchanging the colours. $square$

#result[
*Use with individual bounds.* If $w_j<=c$, no individual excess in that colour exceeds $c$. Otherwise a column can still supply up to 1 with this individual bound if it has two labels, or if its raw sum is at least $1-c$. Indeed a column with raw sum below 1 can supply a further amount up to a combined total of 1 whenever $sum_i min(1,d_i+c)>=1$. This holds in both situations since $2c>1$.
]

// overlap
#pagebreak()
= 10. More overlap than slack

We return to the remaining cases of §5 with $1<z_R<2$, $b>=1$ and $D=b+L<h$. Retain $d_i,u_i,v_i,T$ and the definitions in @omega and @slack. First suppose $Omega>Delta$. Two preliminary observations also apply to $b=1$.

Write $n=R-b-T$, $d_*=d_(R-b)$, and let $o$ count the pairs with positive overlap. The sum of deficits through $R$ is $D+U-Delta>D$, since $U>=Omega>Delta$. Thus $T<R-b$. Both members of any overlapping pair have deficit at least $d_*$. In such a pair $omega_i=1-d_i-d_(bar(i))$. Consequently
$ 2o d_*<=o-Omega, quad U>=Omega+o d_*. $
On the other hand
$ n-L+Delta=sum_(T<i<=R+b)(1-d_i)>=n(1-d_*)+o+Omega. $
To see this use the first $n$ positions after $T$, then the $o$ overlapping pairs. Hence $n d_*>o$ and $d_*<1/2$, giving $n>2o$.

== Choosing the length of the head

Assume now $b>=2$. Write $s=(h-T)_+$. Start with $g=o$ and set
$ m=T+g, quad a=R-m, quad Gamma=Delta+sum_(T<i<=m) d_i, $
$ P=a+Gamma, quad C_*=b+L-Gamma, quad N=(a+b) mod 2. $ <overdata>
We have $m>h$ since $(1+c)s<=Delta<o$. Also $a>=b+2$ and
$ Gamma<=Delta+o d_*<Omega+o d_*<=U, quad Gamma<o. $
Thus $P<h+s$ and $C_*>L+A_0$. If $C_*<1$, necessarily $o=b$, $Gamma>b-1$ and $d_*<=A_0/b<(C_*)/b$.

In just one situation change $g$ to 2 and recompute @overdata. Do this when $C_*<1$, $b=3$ and $T$ is even. Then $s=0$, since $s$ is even and $(1+c)s<3$. After the change $m>=h+2$, $N=1$ and $P<h+1$. In all cases $m>h$, $b+2<=a<=h$ and $C_*>L+A_0$. If $C_*<1$ after any change, the same necessary conditions just noted still hold.

#pagebreak()
== The required difference of pure totals

Use the head of §7. The $a+b$ high labels beyond it have deficit sum $b+C_*$ by @slack. We will choose $P_j$ with sum $P$ such that
$ 0<=p'=P_1-P_0<=1, quad |p'-N|<=C_*. $ <orientation>
These totals are nonnegative since $P>=a>=4$. Apply §9 with $E=f_0=f_1=0$. All the column sums are then actual capacities. The reference split already gives the desired deficits and implies $0<=e_j<=b$ in @esums. Thus all pure tail entries are at most 1. Once @simple is proved the common rounding step and Lemma 6.2 finish the construction.

The original bound in @simple holds by @alt. The bound with both total caps holds by @Ptotal at $i>=h$. For $i<h$, use the prefix slack $delta_i=H(i)-z[i]$ and
$ 2W-G(floor(i/2))-G(ceil(i/2))>=h+(1+c)(h-i), $
$ delta_i>=(1+c)(i-T)_+. $
Indeed the first follows from the slope of $Q$ through $r$, and for the second sum the slopes of $K$ from $T$ when $T<i$. Their sum is at least $P$, since $P<h+s$ before the exceptional change and $P<h+1$ after it. This proves the bound with both caps, so $C_0+C_1>=P$ for the quantities @single.

== Estimates on the single caps

Let $k,l$ now be the counts in colour $j$ and its opposite, and $i=k+l$. If $k<=r$ then
$ 2C_j(I)>=h+(1+c) max(2r-2k,s-1+j). $ <oversmall>
Indeed $2(W-G(k))>=h+(1+c)(2r-2k)$. The two-prefix inequality of §2 permits adding the slack at the index associated with $k$, at least $2k-1+j$. At an index $t<=h$ this slack is at least $(1+c)(t-T)_+$. If the index is $h+1$, the slack is at least $(1+c)s$ by the bound at $h$ and the constancy of $K$ beyond $h$ when $T<h$. If $T>=h$ we need only nonnegativity. These observations give @oversmall.

// overcaps
#pagebreak()
== Estimates above the smaller threshold

Put $epsilon=m mod 2$, $epsilon_0=-epsilon$, $epsilon_1=epsilon$. The signed head values $v_i=z_i-2$ sum to $K_0-Gamma$ and are at least $-d_*$. For the complement $I^c$ within the head, the definition @single gives
$ 2C_j(I)-P = epsilon_j+2(m_j-k)+Gamma+2v(I^c) \
  -2(W-G(i))-2(V-Q(l)). $ <overid>
When $k,l>=r$, omissions of colour $j$ cost at most $m_j-k$ in deficit. The other colour omits at most $ceil(g/2)$ negative terms. Hence
$ 2C_j(I)-P>=epsilon_j+Gamma-2ceil(g/2)d_*. $ <overboth>

For $k>=r$ and $l<r$ there are two bounds by alternation. In colour 1 use the odd terms in the suffix past $2l$. Their sum is at least half the suffix sum less $epsilon d_* /2$, accounting for a possible unmatched last term. This bounds the omitted sum in the opposite colour from below. Use $v[2l]<=K(2l)=G(2l)+2Q(l)$ and pay at most $(m_1-k)d_*$ for the other omissions. It follows that
$ 2C_1(I)-P >= (epsilon+2(m_1-k))(1-d_*) \
  +W-G(2l)-2(W-G(i)). $ <overone>
For colour 0 take the even terms past $2l+1$, with possible correction $(1-epsilon)d_* /2$. Use $K(2l+1)=G(2l+1)+2Q(l)+q_(l+1)$. This yields
$ 2C_0(I)-P >= -1+(1-epsilon+2(m_0-k))(1-d_*) \
  + W-G(2l+1)-q_(l+1)-2(W-G(i)). $ <overzero>
The same inequalities hold for $l>=r$ whenever the indicated prefix fits. If it runs past $m$, the other colour is all present, and @overid gives at least $epsilon_j+Gamma$ directly.

For $k>=r$ the rank difference in @overone is at least $2min(k-r,(r-l)_+)$. For $k>=r+1$ the one in @overzero is at least $2min(k-r-1,(r-l-1)_+)$ by @slope. These are the same comparisons used for @Bside.

// overfinish
#pagebreak()
== Choosing the totals when overlap exceeds slack

First, $2C_0>=P-1$ and $2C_1>=P$. For $k<r$ use @oversmall, since $P<=h+max(1,s)$ and $(1+c)max(2,s-1)>=max(1,s)$ for integer $s>=0$. For $k=r,j=0$ use $(1+c)(s-1)_+$ in the bound for $P-1$. All other cases follow from @overone and @overzero and their extension to $l>=r$.

For $C_*>=1$ this suffices. For $C_*<1$ we need one more estimate according to the parity $N$. Recall $o=b$, $Gamma>=b-C_*$ and $d_*<C_* /b$. In particular $2ceil(g/2)d_*<=b-1$ for $b>=2$.

*If $N=1$, then $2C_1>=P+1-C_*$.*
At $k<r$ use @oversmall with $j=1$ and $(1+c)max(2,s)>=max(1,s)+1$. For $k,l>=r$ use @overboth. For $k>=r,l<r$ use @overone. We gain at least 2 if $k>r$, and at $k=r$ the first term supplies $(m-h)(1-d_*)>=1-C_*$.

*If $N=0$, then $2C_0>=P-C_*$.*
In this case $T$ is even, $g=b$ and $b!=3$, by the exceptional change in @overdata. Thus $s$ is even and $P<h+s$. At $k<r$ use @oversmall as before. At $k,l>=r$ use @overboth, noting $epsilon_0>=-1$.

At $k=r,l<r$ the estimate @oversmall needs improvement only for $s=2$. Then $b>=4$, $T=h-2$ and the odd prefix at $h-1$ has
$ delta_(h-1)>= Gamma-(b-1)d_*-(1+c)>=Gamma-(b-2). $
The first inequality follows by retaining the deficit at $T+1$ and dropping at most $b-1$ others. For $b=4$ use $d_*<=(4-2(1+c))/8$ by the overlap bound. For $b>=5$ use $d_*<1/b$. Now $2C_0(I)>=h+delta_(h-1)>=P$ by the two-prefix estimate.

#pagebreak()
== Finishing the even parity

For $k>=r+1,l<r$ use @overzero. If $m$ is even, its first line is at least $-d_*>=-C_*$. If $m$ is odd, $b$ is odd and $b>=5$ since the value 3 was excluded. Then $m-h>=b-s>=3$ since $s<b/(1+c)$, so $m_0>=r+2$.
- When $k=r+1$ the bracket contributes at least $2(1-d_*)>=1$.
- When $k>=r+2$ and $l<=r-2$ the rank difference contributes at least 2.
- For $k>=r+2$ and $l=r-1$, @overid and $G(i)=W$ give
  $ 2C_0(I)-P >= Gamma-1-2c-2ceil(b/2)d_*>=-C_*. $
  Here $b-1-2c>=(b+1)/b$ for $b>=5$.

These are all possibilities. The admissible difference for the two pure totals is the interval
$ [P-2C_0, 2C_1-P]. $
It is nonempty by the joint estimate, meets $[0,1]$ and, by the strengthened bounds just proved, intersects the interval described by @orientation. Concretely the left endpoint is at most $min(1,N+C_*)$ and the right endpoint is at least $max(0,N-C_*)$. Take any point of the intersection. Section 9 gives the required groups, @simple gives the real allocation, and §7 rounds it. The pure children are handled by induction and the mixed child by Lemma 6.2.

#result[
*Cases left.* For $b>=2$ only the following situation remains,
$ Omega<=Delta quad "and" quad J_j>D_j " for some colour " j. $
Section 11 treats it. Section 12 treats $b=1$, including the case $Omega>Delta$.
]

// imbalance
#pagebreak()
= 11. An imbalance between the colours

Let $b>=2$, $Omega<=Delta$ and $J_j>D_j$ for some colour in the original reverse pairing. Use the notation of §5, and put
$ n=R-b-T, quad d_*=d_(R-b), quad S=sum_(i<=R-b)d_i, quad B=sum_(R-b<i<=R)d_i, $
$ delta=b+L-S. $
Only the first $R-b$ labels can contribute to $J_j$, since the remaining first-half labels have mates above 1. Thus $n>0$. By @slack and the last $b$ pairs,
$ delta=Delta-Omega+sum_(R-b<i<=R) (d_i+d_(bar(i))-1)_+>=0, $
$ Delta=U+delta-B, quad b d_*<=B<=A_0=b-U. $ <balance>

Write $lambda=z_(R+b+1)$. Let $l$ be the nonnegative alternating difference of the low sums, $l<=lambda<=1$, and $v$ the nonnegative alternating difference of the first $R-b$ deficits, $v<=d_*$. In the failing colour put
$ M_0=sum_(i<=R-b, i in j) min(d_i,z_(bar(i))). $
The following directly describes the possible failure.

- If $b$ is even, colour 1 has the larger deficit sum and the smaller low sum. Only it can fail. Substitution gives $delta+2M_0<v+l$. The last prefix member is in this colour and is paired with $lambda$. Thus $M_0>=min(d_*,lambda)$ and $delta<|lambda-d_*|$.
- If $b$ is odd, a failure in colour 0 would require $delta+2M_0<v+l-1$. But now colour 0 contains the last prefix member, and $v+l-1<=min(d_*,lambda)<=M_0$. So again only colour 1 can fail. Its condition is $delta+2M_0<1-v-l$.

These parity comparisons apply also at $b=1$. In particular, always
$ 0<=delta<1, quad n d_*>=S=b+L-delta>b-1, quad
  2b d_*<=b+delta-Delta. $ <elementary>
When $L>1$ the two similarly ordered lists in $M_0$ have totals at least $(b+L-1)/2$ and $(L-1)/2$. For the first use the failure and for the second use the alternating low sums. By Chebyshev as in §7,
$ 4h M_0>=(b+L-1)(L-1). $ <cheb>

#pagebreak()
== Selecting an even head when necessary

Put $s=h-T$, now allowing negative values. We have $s<=Delta/(1+c)$ and $n=h+s-b>=b$. Also $b<=h/2$. This follows from $n>=b$ if $s<=0$. Otherwise $Delta>1$ implies $d_*<1/2$ and $n>2b-2$ by @elementary. Using $s<9(b+1)/16$ gives $h>(39b-41)/16$, which excludes $b>h/2$ since $h>=128$.

Use a head $m=T+g$ and the notation $F,q,Gamma$ of §8. Thus $F$ is the sum of the first $g$ positive deficits. In particular
$ F<=g min(d_*,S/n) quad "provided" g<=n. $
The following choices always have $h<=m<=R-b-2$, so $a=R-m>=b+2$.

*Choice I.* If $Delta<=1$ or $T>=h+2$, use $g=0$, except when $T$ is odd, $delta-B>c$ and $U<1$. In that exception take $g=1$. Indeed $T>=h$ in this choice. At $g=0$ use $n>=b>=2$. At $g=1$ use $F<=d_*<(1-c)/b$ and $n d_*>b-1$ to obtain $n>=3$.

*Choice II.* Otherwise $Delta>1$ and $s>=-1$. Choose an even $m=h+w$ by the following table.

#tab((1.76fr,1.15fr),
 [*Condition*],[*Choice*],
 [$2<=b<=7$],[$w=4$],
 [$b>=8$, $Delta<=5/2$, $d_*<=2/5$],[$w=4$],
 [$b>=8$, $Delta<=5/2$, $d_*>2/5$],[$w=6$],
 [$b>=8$, $Delta>5/2$],[$g=b$ or $b-1$ to make $m$ even]
)
In the first row $s<=4$, $g<=8$ and $n>=h-8$. In the next two $s<=1$ and $g<=7$. In the last three rows $g<=b$ and $n>2b-2$. These give the required size bounds, using also the lower bound on $w$ below.

#pagebreak()
== The margin left by Choice II

We claim $w-F>=2$. In Choice II the parity comparison gives $2M_0<3/2$, so @cheb implies $L<=1+sqrt(3h)$. For $b<=7$,
$ F<=8(8+sqrt(3h))/(h-8)<2. $ <smallb>
The fraction decreases with $h>=128$. In the middle two rows use $F<=g d_*$ with $g<=5$ or $7$, respectively, and $d_*<1/2$. In the last row
$ w-F >= b-1-s-(b+1-Delta)/2 >= (b-3)/2-s_+ /9. $
This is at least 2 if $b>=9$ by $s<9(b+1)/16$, or if $b=8$ and $s<=4$. For $b=8$ and $p>=9$ we have $(1+c)5>=9>Delta$. For $p=8$ the only other possibility is $s=5$, forcing $d_*<1/144$ by @elementary. But then $n=125$ contradicts $n d_*>7$.

Thus $w-F>=2$ in Choice II. In either choice $Gamma=Delta+F<=b+3<=3h/4$, since $F<=B$ for $g<=b$ and otherwise @smallb applies.

== How much excess to allow

Define
$ E_*=(delta-B+F)_+=(Gamma-U)_+. $ <reference>
We will need two estimates.
+ If $E_*>1$, we must be in Choice II with $b<=7$ and $g>b$. We have $E_*<1.172$, improved to $E_*<1.14$ for odd $b$.
+ In the case $E_*>c$ and $Delta<E_*+1$, the head is even. We have $F<3/5$ if $b$ is even and $F<1/2$ if $b$ is odd.

Call the hypotheses in the second assertion condition $(Z)$. The estimates ensure that the reference amount in the column construction and the actual excess needed on the pure labels can both be bounded. We give the numerical details because the smallest induction step has $h=128$ and $c=7/9$.

// estimates
#pagebreak()
== First estimate for the reference amount

We have $E_*<=delta<1$ whenever $g<=b$, since $F<=B$. Thus $E_*>1$ requires $g>b$, which occurs only in the first row of Choice II. Write $epsilon_b=1$ for even $b$ and zero for odd $b$. By the parity comparisons,
$ delta+2M_0<1+epsilon_b d_*. $
Using $B>=b d_*$, $d_*>=S/n$ and $F<=g S/n$ gives, with $k=g-b+epsilon_b$,
$ E_*<1-2M_0+k S/n. $
Put $y=(L-1)_+$. By @cheb we have $y^2<=4h M_0$ and $S<=b+1+y$. Since $n>=h-8>=120$, we have $15h<=16n$. Completing a square gives
$ k y-2n M_0<=k y-15/32 y^2<=8/15 k^2. $
It follows that
$ E_*<1+(k(b+1))/120+k^2/225. $ <aboveone>
Since $g=4+s$ and $s<9(b+1)/16$, we get the following table. The last row bounds the two added terms, rounded upward to thousandths.

#tab((1.54fr,1fr,1fr,1fr,1fr,1fr,1fr),
 [*$b$*],[2],[3],[4],[5],[6],[7],
 [Bound on $k$],[4],[3],[3],[2],[2],[1],
 [Added terms],[0.172],[0.140],[0.165],[0.118],[0.135],[0.072]
)
This proves the first estimate, since the inequality in @aboveone is strict. Moreover, when $E_*>1$,
$ delta-d_*>1-(g-b+1)S/n>=1-4(8+sqrt(3h))/(h-8)>0. $
The first inequality uses $F-B+d_*<= (g-b+1)S/n$. We also have $F-B<=3(8+sqrt(3h))/(h-8)<c$ in this case.

== Second estimate, condition $(Z)$

In Choice I with $g=0$, $(Z)$ implies $delta-B>c$ and $U<1$, since $Delta-E_*=U$. The rule for choosing $g$ means $m$ must be even. The exception $g=1$ gives even $m$ and $F<=(1-c)/b$. This proves the assertions for Choice I.

#pagebreak()
In Choice II the first estimate implies $Delta<E_*+1<5/2$, so $s<=1$. The row with $w=6$ would give $E_*<=max(0,1-(b-g)d_*)<c$ since $b>=8$, $g<=7$ and $d_*>2/5$. Hence $w=4$ and $g<=5$. For $b>=8$ we have $(b-g)d_*<1-c$ and therefore
$ F<=g d_*<5(1-c)/(b-5)<=10/27. $

For $b<=7$ assume for a contradiction that $F>=F_*$, where $F_*=3/5$ for even $b$ and $1/2$ for odd $b$. Using $S>=n F/g$, $delta>c+B-F$, $B>=b F/g$, and $n=h+g-4-b$, obtain
$ L-1>=n F/g-b+delta-1>(h-4)F/g-b-(1-c)>=X, $
$ X=(h-4)F/5-b-2/9>0. $
As $2M_0<1+epsilon_b d_*-delta$ and $d_*>=F/g$, @cheb yields
$ X(X+b)<2h(2/9+(1-(b-epsilon_b)/5)F). $ <contra>

This is impossible. Divide by $h F$. On the left both $X/h$ and $(X+b)/F$ are positive and nondecreasing in $h,F$, while the right side is nonincreasing. It suffices to use $h=128$ and $F=F_*$. For fixed parity the left minus right before division increases with $b$, since $X+b$ is independent of $b$ and the coefficient of $b$ in the difference is $2h F/5-(X+b)>0$. Its values at $b=2,3$ are respectively $291904/50625$ and $7444/2025$, both positive. This proves the second estimate.

Under $(Z)$ we again have $delta>d_*$, because $F-B+d_*<=F<3/5<c$. Thus under either $(Z)$ or $E_*>1$ we have
$ delta>d_*, quad F-B<c. $ <deltaabove>
If $b$ is even in either situation, the sharper inequality $delta<|lambda-d_*|$ from the start of the section forces $L>=lambda>delta+d_*$. For odd $b$ use $l<1-delta$.

// reference
#pagebreak()
== Setting the reference amount

Use
$ E=cases(c & "if " b " is even and " (Z) " holds", min(E_*,1)&"otherwise for even " b, min(E_*,Delta)&"for odd " b). $ <choiceE>
We have $0<=E<=Delta$. For even $b$ the only possible issue would be $E_*>Delta$, which requires $F>U$ and $g>0$. In Choice II we already have $Delta>1$. In the exception to Choice I, $Delta=U+delta-B>c$ and $(Z)$ holds. These facts justify @choiceE. They also show that for odd $b$, $E<E_*$ forces $(Z)$ and $U<F$.

Set $C_*=b+L-Gamma+E$. Then the high deficits beyond the head sum to $b+C_*-E$ by @slack. If $E=E_*$ we have $C_*>=A_0+L$. Otherwise
$ C_*=A_0+L-(E_*-E). $
For even $b$ with $E<E_*$, the head is even and $C_*>=max(A_0,L)$. Indeed either $(Z)$ or $E_*>1$ applies. By @deltaabove the reduction $E_*-E=delta+F-B-E$ is at most $L$. For the comparison with $A_0$ there are two possibilities.
- If $E=1$, then $delta<1-d_*$, so
  $ E_*-1<= F-B-d_*<=(g-b-1)d_*<=b d_*<=A_0. $
  Here $g<=2b+1$ by the table for $k$.
- If $E=c$, then $U<1+F$ from $(Z)$, giving $A_0>b-1-F>2/5$. The reduction is less than $1.172-7/9<2/5$.

For odd $b$ under $(Z)$ we always have $C_*>1$. If $E=E_*$, use $A_0>b-1-F$ and $F<1/2$. If $E=Delta<E_*$, use $C_*=b+L-F$.

== Prescribing the excess bounds

Take
$ f_0=min(E/2,B_0), quad f_1=E-f_0, quad d=f_1-f_0=(E-2B_0)_+. $ <fchoice>
By @Bs, $f_j<=B_j$ and $d<=min(E,(1+c+E-Delta)_+)$. We have $f_0<=E/2<c$ and $f_1<=E<2c$. In one case we will decrease the actual allowance for colour 1, keeping @fchoice as the reference.

// quotachecks
#pagebreak()
== Prescribing the pure totals

As in §9 take $N=(a+b) mod 2$. Choose $p'$ by the rules below and set
$ P_1-P_0=Y=p'+d, quad P_1+P_0=a+Gamma, quad x=Y-q. $
These conventions agree with @quota and with $P'_j=P_j-f_j$. In particular $s_j>=D_j^h+f_j$ is equivalent in the two colours to $|p'-q|<=Delta-E$.

+ When $m=T$ and $Delta<=1$, take $p'=(Delta-2B_0)_+-d$ for even $m$, and $p'=1$ for odd $m$.
+ Otherwise start with $p'=q$, increasing it to $max(q,1-C_*)$ for $N=1$ or decreasing it to $min(q,C_*)$ for $N=0$.
+ In either rule, if $m$ is odd and $b=2$, use $p'=1-min(d,U)$.

We verify $0<=p'<=1$, $|p'-N|<=C_*$, $|p'-q|<=Delta-E$ and the single total bounds of §8. Here $m$ odd implies $m=T$ by construction. In rule 3 we have $q=1$ and $N=1$. If $d>0$ then $E=delta-B>0$, $Delta-E=U$ and $delta>B>=2d_*$. The even-$b$ parity comparison implies $L>delta$ and hence $C_*>=L>d$. Thus the change in rule 3 satisfies both difference constraints.

== Rule 1

Here $C_*>=b-1>=1$. If $m$ is even, $q=0$ and @fchoice gives
$ 0<=p'<=(Delta-E), quad s_0=min(B_0,Delta/2), quad s_1=Delta-s_0<=B_1. $
For odd $m$ we have $0<=x<=d$. Therefore $s_0<=Delta/2$ and $s_1<=(Delta+d)/2<=B_1$. To see the last comparison, use $B_1>=Delta/2$ at $d=0$, and otherwise $d=E-2B_0<=Delta-2B_0$ and $B_0+B_1>=Delta$. Case 1 of §8 applies.

#pagebreak()
== Rule 2 with odd head

Here $m=T>=h+3$ and $q=1$. We have $E<=1$. The difference $p'-q$ is zero except in rule 3 or when $b$ is odd and $C_*<1$. In the latter case $b>=3$ and
$ 1-C_*<=Delta-E-b+1<=Delta-E-2. $
Thus $|p'-q|<=Delta-E$. If $x<0$, then $-1<=x$ and $-x<=Delta-2c$, since rule 3 leaves $x>=0$. Use case 3 of §8. If $x>=0$, use case 2, since $x<=d<=min(1,Delta)$.

== Rule 2 with even head

We have $q<=d_*$. For $N=0$, $b$ is even, $C_*>=A_0>=b d_*$ and $p'=q$. For $N=1$, $b$ is odd. If $C_*<1$, then $E=E_*$ and $b>=3$. We have $b-F>=1$, since either $g<=b$ and $F<=B<=A_0<=C_*<1$, or $g>b$ and $F<2$. Hence
$ Delta-E=b+L-C_*-F>=1-C_*. $
This proves $0<=p'-q<=Delta-E$ in all cases, so $0<=x<=Delta$.

Also $Y<=2$. Indeed this holds if $E<=1$, and for $Delta>=E+1$ we have $d<=c$ by @Bs. The remaining case with $E>1$ satisfies $(Z)$ and has odd $b$, $C_*>1$, $p'=q<=d_*<1/2$ and $E<1.14$. Here $g>b$ and hence $Delta>1$, which gives $d_*<1/2$ by @elementary.

For $g=0$ apply case 2 of §8. For Choice II, @margin follows from $w-F>=2$. In the exceptional $g=1$ of Choice I, $q=F$ and $p'=q$ since $N=0$ or $(Z)$ with odd $b$. Thus $F<=Y<=F+1$, $F<=(1-c)/b$ and $m-h-F>=2-F>=max(1+c-Y,Y)$. Use case 4 of §8 in both situations.

// realcaps
#pagebreak()
== Verifying the extra conditions of §8

The conditions in @basic now hold. For Choice II use $m_0=m_1$, $m-h-F>=2$, and $0<=D_1^h-D_0^h<=1$. These imply $m_j-r>=D_j^h$ and $m_0-r>=D_0^h+1$. In Choice I the first bounds are immediate. The extra unit in colour 0 is available whenever $m>=h+2$, including the $g=1$ exception where the only added deficit is in colour 1.

Use actual allowances $w_j=f_j$, except for odd $b$ under $(Z)$, where $w_1=min(c,f_1)$ and $w_0=f_0$. In applying §8, use these actual allowances. Suppose $w_1>c$. Then $E>c$, so $(Z)$ cannot hold. Hence $Delta>=E_*+1>=E+1$. Since $E/2<c$ we have $f_0=B_0$, giving $w_1<=Delta-1-B_0$ and $w_0+w_1<=Delta-1$. In Choice I, $Delta>1$ forces $T>=h+2$. Thus the extra unit in colour 0 is present in either choice and @special follows. This verifies the head cuts subject to the individual excess bounds.

== Orienting the columns

We apply §9. We always have $0<=p'<=1$ and $|p'-N|<=C_*$. When $E=E_*<=1$ and we are outside the odd case of $(Z)$, the usual hypotheses @usual hold.

- For even $b$ with $E<E_*$ we have $N=0$ and $C_*>=max(A_0,L)$. Hence $|p'-l|<=min(1,C_*)$ and the first variant of §9 applies.
- For odd $b$ under $(Z)$ the head is even, $N=1$, $C_*>1$ and $l<1-delta$. We have $p'=q<=d_*<delta$ in rule 2. In rule 1, $p'<=Delta-E<=1-c<delta$ as $F=0$ and $delta>c$. Thus we can take $theta=1-l-p'$ with the odd columns in colour 1. If $C_*>=A_0$ this follows from the second variant. We verify its alternative hypothesis below when $C_*<A_0$.
- For odd $b$ and $E>1$ outside $(Z)$, the head is again even. Here $E=E_*$ and $C_*>=A_0+L$. Use $p'=max(q,1-C_*)$, $q<=d_*<delta$ and $l<1-delta$. Since $C_*>=L>=l$, we obtain $0<=1-l-p'<=min(1,C_*)$. Use the second variant again.

// odds
#pagebreak()
== The odd case of $(Z)$

In this case $b>=3$, $U<1+F$, $E>c$, $F<1/2$, and $g<=5$. We need some additional estimates, both for the orientation and to ensure $w_1<=c$.

If $L>=E_*$, the high deficits after their first $b$ terms in decreasing order have sum at least $b$. Indeed this sum is $b+L-(Gamma-U)$. Thus every raw pair sum is at least 1 by the first argument of @columnbound, and $M=0$. Also $C_*>=A_0$ since $E_*-E<=L$.

Suppose $L<E_*$. Then $S=b+L-delta<b+F$. In Choice II, $F<=g S/n$, $n>=h-1-b$ and $g<=5$. For $b<=7$ this gives
$ F<5b/(h-6-b). $
For $b>=9$ use $F<5(1-c)/(b-5)$. In Choice I use $F<= (1-c)/b$. In all cases
$ F<0.127 quad (b=3), quad F<0.31 quad (b>=5). $ <oddf>
Here $d_*<(2/9+F)/b$ because $b d_*<=B<1-c+F$.

In the notation of §9 the first $2b$ high deficits in decreasing order account for $A_0+B$. The others have sum $S-F$ and are each at most $d_*$. Put
$ Z=(S-F+E)/(2b)>(b-1-F+c)/(2b). $
We have $Z>0.44$ and $d_*<0.12$ by @oddf, separating $b=3$ and $b>=5$. The last column has $t_(2b)>=Z$, by charging each block after a multiple of $2b$ to that multiple. After removing the first $2b$ terms, the remaining column sums differ by at most $d_*$ by interlacing. Hence each remaining raw sum is at least $(S-F)/(2b)-d_*$. It follows in particular that
$ t_b>=delta_b+Z-d_*>=1-U+Z-d_*. $
If $C_*<A_0$ then $E=Delta<E_*$ and $U<F$. Thus $t_b>1$ since $0.44-0.12-0.31>0$, and $t_(2b)>1/3>=1/b$. This supplies the alternative condition of §9.

#pagebreak()
== Total shortage for odd $b$ under $(Z)$

Continue with $L<E_*$. Every raw pair contains one of the largest $b$ deficits, say $delta_i$. Its other column has at least $(S-F)/(2b)$ by the last-column bound. Its own column has at least $(S-F)/(2b)-d_*$ besides $delta_i$. For a deficient pair it is therefore necessary that
$ 1-delta_i>(S-F)/b-d_*>1-(1+2/9+2F)/b. $
The last expression exceeds $1/2$ at $b=3$, and $3/5$ at $b>=5$, by @oddf. Since $sum_(i<=b)(1-delta_i)=U<1+F$, at most two pairs are deficient. Each lacks at most $E/b$. Thus for all odd $b$ under $(Z)$, including $L>=E_*$,
$ M<=2E/b<=2 dot 1.14/3<c. $ <oddM>

== Ensuring both colour requests are nonnegative

Return to all the choices of §11. Write $v'$ for the difference between odd and even raw column sums in §9. We must check $|v'-theta+f_A-f_B|<=b$ in @esums.

For $b>=3$ and $E<=1$, use $0<=v'<=1$, $-1<=theta<=2$ and $|f_A-f_B|<=1$. If $E>1$, our choice has $0<=theta<=1$ and $E<1.14$. At $b=2,N=0$ use $0<=theta<=1$ and $E<=1$.

At $b=2,N=1$, the head is odd, $m=T$, and $A'$ is colour 1. By rule 3, $theta=min(d,U)+-l$ and $f_A-f_B=d$. The lower bound $-2$ is immediate. For the upper bound, if $d<=U$ use $v'+l<=2$. Otherwise $v'<=U+B$. Indeed the first two deficits differ by at most $U$, and the remaining alternating sum starts with a deficit at most $B$. As $d<=E=delta-B$ here,
$ v'-theta+d<=B+l+d<=delta+l<2. $
This proves the required nonnegativity in all cases.

// finish-odd
#pagebreak()
== Meeting the actual allowances

By @eraw, @realize holds with $w_j=f_j$ since $M<=E$. For odd $b$ under $(Z)$ use $w_1=min(c,f_1)$. Their sum is still at least $M$ by @oddM. In this orientation $2chi_A<=C_*$. Indeed this follows from the odd-column clipping bound when $C_*>=A_0$. In the alternative with $t_b>1$, the odd clipped sum is at least $(b+1)/2$ while twice the odd reference sum is $b+C_*+v'<=b+C_*+1$. Hence @eraw gives
$ 2(e_1-L_1^e)<=2f_1-theta<=2E-delta+p'<=delta+2F-2B+p'. $
Here we used $l<1-delta$ and $E<=E_*=delta+F-B$. In rule 2, $p'=q<=d_*$ and $F<=g d_*$ with $g<=5<=2b-1$. As $B>=b d_*$, the last bound is at most $1+F<3/2<2c$. In rule 1 use $p'<=1-c$ and $F=0$ to get at most $2-c<2c$. This verifies @realize.

== Individual excess

If $a>=3b+1$, each column contains at least two labels, even after a possible transfer. In fact column 1 starts with at least three in this case, and at most half of those after the first, rounded up, are transferred.

If $a<=3b$, we have $g<=b$, since $g>b$ requires $b<=7$ and $a=h-4$. Thus $n=a-b+g<=3b$. At $b>=3$ we obtain
$ d_*>(b-1)/(3b)>=2/9>=1-c. $
At $b=2$ we must have $g=0$. Choice II has $a=h-4>6$, and $g=1$ in Choice I would give $n<=5$, $d_*<1/9$ and $n d_*>1$. Thus $n<=4$, $d_*>1/4$. Each column retains its first label, whose deficit is at least $d_*$.

In both size ranges Lemma 9.1 therefore gives the individual bound $c$. Section 8 supplies the cuts. Apply §7’s joint rounding and Lemma 6.2 to finish the case $b>=2$.

// lone
#pagebreak()
= 12. One extra high label

Here $b=1$, so there are $R+1$ high labels, meaning those with $z_i>1$, and $R-1$ low labels. Write
$ w=d_R, quad v=d_(R+1), quad 0<w<=v<1. $
Let $l$ be the nonnegative alternating difference of the low sums. We must treat $Omega>Delta$ or, with $Omega<=Delta$, a failure $J_j>D_j$. We claim
$ h-1<=T<=R-3, quad Delta+v+w+l<2. $ <lonebound>
In the overlap case use $n>2o=2$ from §10 and $Delta<1-v-w$. In the failure case the parity argument of §11 shows that colour 1 fails, and $delta<1-l$. Since $Delta=1-v-w+delta$ the strict inequality follows. This colour needs a positive even deficit at or before $R-1$, hence at or before $R-2$. Finally $Delta>=(1+c)(h-T)_+$ gives the lower bound.

== The plan for $T>=h$

Use the head in §7 with $m=T$ or $T+1$, and the notation of §8. The $a+1$ high labels after the head have deficit sum $2+L-Gamma$ by @slack. Give the low values entirely to pure. On the remaining high labels give mixed an increment $1-e_i$ with $0<=e_i<=1$ and $sum e_i=1$. The pure values there are $1-d_i+e_i$. We need each colour’s pure tail total to be $P_j=a_j+s_j$, with $s_0+s_1=Gamma$.

For the moment denote the required sum of the $e_i$ in colour $j$ by $E_j$ and the sum of the $d_i$ in it by $V_j$, both on the high tail. For $0<=E_j<=1$ the minimum pure excess is $(E_j-V_j)_+$. Use the raw deficits first. If the excess exceeds $c$, two labels suffice to bound the individual excess by $c$, as in §9.

We will arrange these $a+1$ labels as a single group in the second assertion of Lemma 6.2. We explain the requisite concentration of deficit after fixing the colours.

#pagebreak()
== Two arrangements

*Arrangement I.* Give $a_0$ high labels to colour 0 and $a_1+1$ to colour 1. Alternate the low labels in decreasing order starting from 0. For even $m$ alternate the high deficits in decreasing order starting from 1. For odd $m$ give the two largest to colour 1 and alternate the rest from 0. Thus $v'=V_1-V_0$ satisfies $0<=v'<=v$ for even $m$, and $0<=v'<=v+w$ for odd $m$. Substitution in the pure totals gives
$ E_0=1-(v'+l+s_1-s_0)/2, quad E_1=1-E_0, $
$ E_0-V_0=s_0-(L+l)/2, quad E_1-V_1=s_1-1-(L-l)/2. $ <arrone>

*Arrangement II.* For odd $m$ give $a_1$ high labels to each colour. Alternate the low labels from 1 and the decreasing high deficits from 0. Then $v'=V_0-V_1 in [0,v]$, and
$ E_1=1-(v'+l+s_0-s_1)/2, quad E_0=1-E_1, $
$ E_1-V_1=s_1-(L+l)/2, quad E_0-V_0=s_0-1-(L-l)/2. $ <arrtwo>
In both arrangements colour $j$ gets $h+a_j$ tail labels, as required.

== A subset carrying enough deficit

Write
$ gamma=1/(2p-1), quad rho=(1+gamma)/2=p/(2p-1), quad beta=1-rho. $
For the second assertion of Lemma 6.2 we need at least $rho$ of mixed deficit on a subset of at most $ceil(a/2)+1$ labels. This holds if either $E_j>=rho$ since each colour has at most that many high labels. It also holds if one $e_i>=gamma$, by taking that term and the largest half of the remaining $a$ terms, rounded up.

#pagebreak()
== Concentration when the two sums are close

Suppose $E_j<rho$ for both colours, so also $E_j>beta$.

When $Delta>=2gamma$, all our constructions allow at least $gamma$ total pure excess in colour 1. Put $gamma$ of its mixed deficit on one label, then use all remaining raw capacity before adding further excess. The resulting total excess is at most
$ max(gamma,E_1-V_1). $
Indeed the forced placement wastes at most $gamma$ if some raw capacity goes unused. If all raw capacity is used, the excess is exactly $E_1-V_1$. The individual bound holds since $E_1<rho<c$.

When $Delta<2gamma$ we will have $m=T$ and alternating high deficits, so $V_0+V_1>=2-2gamma$ and $|V_0-V_1|<=1$. In each colour take the largest half of the raw deficits, rounding up the count. This gives at most $ceil(a/2)+1$ labels altogether. By drawing from the largest first we can put on them a total of at least
$ min(E_0,V_0/2)+min(E_1,V_1/2). $
If both minima use $E_j$ the sum is 1. If both use $V_j/2$ it is at least $1-gamma$. Otherwise it is at least $beta+(1-2gamma)/4$. Each bound is at least $rho$ since $gamma<=1/15$.

#result[
*Rounding.* Fix the subset just constructed. Its sum of mixed increments must be at most its size minus $rho$. Keep this bound with the intermediate node of §7. Thus the integral allocation retains the hypothesis of Lemma 6.2. Neither the quotas $s_j$ nor the individual choices $e_i$ need to be fixed under rounding.
]

// lone-caps
#pagebreak()
== The choice at $T>=h$, $Delta<=1$

Use $m=T$. If $m$ is even take arrangement I with
$ s_0=min(B_0,Delta/2), quad s_1=Delta-s_0, quad
  f_0=s_0, quad f_1=min(gamma,Delta/2). $
If $m$ is odd take arrangement II with
$ s_0=s_1=Delta/2, quad f_0=0, quad f_1=s_1. $
The requests are in $[0,1]$ by @lonebound. The allowances cover the excess by @arrone and @arrtwo and permit the concentration just proved. By @Bs, @basic and case 1 of §8 apply, including the odd exception for colour 0.

== The initial choice at $T>=h$, $Delta>1$

Try $m=T$ and arrangement I. Put
$ t=min(c,Delta/2,B_0), quad s_0=t, quad s_1=Delta-t, $
$ f_0=t, quad f_1=max(gamma,s_1-1). $
Again @lonebound gives valid requests and @arrone shows that the allowances suffice. We have $f_1<=Delta/2<=B_1$ since $Delta<2$, and @basic follows. If $f_1>c$ we can use at least two high labels in colour 1, and necessarily $t=B_0$ since $Delta<2$ and $2c>1$. Then
$ f_1=Delta-1-B_0, quad f_0+f_1=Delta-1, quad s_1-f_1=1. $
Thus @special is satisfied even if $m_0=r$.

For $T>=h+2$ the ordinary total bounds hold by case 2 of §8, since $x=Delta-2t$. For $T=h,h+1$ this choice works whenever $s_1<=B_1$. Indeed $s_0<=B_0$ so use @largek for either colour at $k>=r$. Below $r$ use $c_j(I)>=m_j-k+V-Q(k)>=1+c$. Only $k=r-1$, $j=1$, $s_1>1+c$ can need more since $s_1<2$. In that event §8 already proved $B_1(I)>=f_1=s_1-1$ at $k=r-1$, and $m_1-k>=1$ gives the rest.

#pagebreak()
== Enlarging the head by one label

It remains at $T=h,h+1$ to handle $s_1>B_1$ for the initial choice. By @Bs this implies $t=c$, $Delta>2c$, $B_0>c$ and $B_1>c$. Indeed $t=B_0$ or $t=Delta/2$ would give $s_1<=B_1$.

Increase $m$ to $T+1$. Write $F=d_m<=w$, $Gamma=Delta+F<2$, and let $j$ be the colour of this new head label. In replacing the head, the minima $B_0,B_1$ do not decrease. To see this, delete the added term of zero positive part from a minimizing set if the required count remains at least $r$. Otherwise replace it by an omitted original term of its own colour. Such a term exists since both original counts are at least $r$.

Take the new assignment
$ s_j=Gamma-c, quad s_(1-j)=c, quad f_j=max(gamma,Gamma-c-1), quad f_(1-j)=c. $
Use arrangement II if $T=h$ ($j=0$), and arrangement I if $T=h+1$ ($j=1$). In both cases $v'+l+Gamma-2c<2$ by @lonebound and $Gamma-2c>0$. Hence @arrone and @arrtwo give valid requests within the stated allowances. Both allowances are at most $c$, and $s_j-f_j>=F$ since $Delta>2c$. We have $m_j=r+1$, so @basic holds.

Only the ordinary total in colour $j$ needs checking. For the opposite colour use @largek and $B_(1-j)>c$ at $k>=r$, and $m_(1-j)-k>=1$ below $r$. For the new colour use $m_j-k>=2$ below $r$, and $B_j(I)+1$ at $k=r$ by the definition of $c_j(I)$. At $k=r+1$, $l>=r$ use the signed total, with no deficits omitted. For $k=r+1$, $l<r$ delete the added term. This gains at least 1 in $G(i)$ on restoring it since $i<=h$, and gains $F$ from its negative signed value. Thus $c_j(I)>=B_j+1$ here too. These bounds suffice since $Gamma-c<2-c<1+c$.

This finishes the cases with $T>=h$ by the concentration and rounding argument.

// short-head
#pagebreak()
== The short head $T=h-1$

Put $Delta=1+c+alpha$, where $0<=alpha<1-c$ by @lonebound. Use a head of $h-1$ labels, with counts $r,r-1$. All have $z_i>=2$. As usual give mixed its unit on each, together with the $G$ layers through $h-1$, now of total $W-1$. With the baseline this head is saturated. We prescribe pure tail totals
$ P_0=r+t, quad P_1=r+1+c+alpha-t, quad 0<=t<=alpha. $
We allow no pure excess above 1 in colour 0, and at most $c+alpha-t$ in colour 1 with each excess at most $c$.

As in §8 subtract another unit on every head label after the mixed unit, leaving $u_i=z_i-2$. For head counts $k,l$, $i=k+l$, the original bound is
$ u(I)<=G(i)+Q(k)+Q(l). $
By @three’s computation, colour 0 can lose at most $t$ from this bound, and only at $k=r$. Indeed the total cap is $V+r-k-t$. For colour 1 the total cap is $V+r-1-l-c-alpha+t$. At $l=r-1$, $Q(l)=V-c$ so the loss is at most $alpha-t$, including for a nonempty selection from the tail. At $l<=r-2$ the total cap suffices since $c+alpha-t<1$. For a partial tail selection the first two gains up to $r$ are at least $c$ each, which cover the individual and total excess bounds.

Let $b_0,b_1$ be the minimum slacks of the original bound over $k=r$ and $l=r-1$ respectively. Both are nonnegative by @ubound. The union of minimizers is the whole head. Its slack is
$ W-1+2V-c-(K_0-Delta)=alpha. $
By concavity applied on the union and intersection we get $b_0+b_1>=alpha$. Take $t=max(0,alpha-b_1)$. This covers both single losses, and the joint loss is exactly covered by the whole-head slack. Thus all cuts hold. Moreover $A t$ is an integer, since the head slacks and $alpha$ are integral in the original units.

#pagebreak()
== One increment larger than one

After this short head we have $h+2$ high labels. Split their decreasing deficits alternately from colour 0, with difference $v'=V_0-V_1<=v$. Split the low values alternately from colour 1 with difference $l$. These counts give $R$ labels in either colour, including the head. Set
$ xi=(Delta-v'-l)/2-t=1-V_0+(L-l)/2-t. $
The second formula follows from $V_0+V_1=2+L-Delta$ and shows that $A xi$ is an integer. By @lonebound,
$ xi>Delta-1-t>=c, quad xi<=Delta/2<1-w. $

Choose a high label of colour 0 with deficit at most $w$ and give it mixed increment $1+xi$. Such a label exists since at most one deficit exceeds $w$. Give 1 to the other $r$ high labels of this colour. The pure remainders are nonnegative, at most 1, and with the low values have total $P_0$ by the formula for $xi$.

In colour 1 give mixed $1-e_i$ on the $r+1$ high labels, with $0<=e_i<=1$ and $sum e_i=xi$. This gives the required pure total $P_1$, and the excess needed is
$ (xi-V_1)_+=(c+alpha-t-(L+l)/2)_+<=c+alpha-t. $
Use the raw deficits first, distributing additional excess among labels and keeping each excess at most $c$. This is possible since $xi<=1$ and there are at least two labels. All capacities and targets here are integral in the original scale. Give the low labels entirely to pure.

The preceding head cuts now give the remaining allocation integrally. Each pure child is majorized and has the support required by induction. The mixed child needs a separate argument because of the increment $1+xi$.

#pagebreak()
== Taking a test on the short head

The saturated head is searchable at $2p-1$ tests. Take an alternating balanced first cut on it, using Theorem 4.1 and $cal(D)(p-1)$ as in §6. The pure head counts are $r,r-1$. All three child heads are saturated. In fact the two pure counts, truncated at any dyadic capacity, add to the parent count truncated at twice that capacity. For capacities at most $r/2$ both fill the capacity, and for capacities at least $r$ both fit. Apply the saturation argument of §6.

We now use the colours of this new test, independently of the previous colours. Split the baseline $u'$ on every added label into its two descendant baselines as in §6. The $p$ layer in units of $A$ splits into $rho$ pure and $beta$ mixed. The next layer, for $p-1$, splits into $beta$ pure and $rho$ mixed by Pascal’s identity.

Put the $r$ rows of increment 1 from colour 0 in the larger pure head’s new colour, giving $rho$ to pure and $beta$ to mixed. Put the other $r+2$ high rows in the smaller head’s new colour. On the row of increment $1+xi$ give $xi$ to pure and 1 to mixed. On the $r+1$ rows of increments $1-e_i$ give
$ rho-e_i+z'_i " to pure, and " beta-z'_i " to mixed, where" $
$ (e_i-rho)_+<=z'_i<=min(beta,e_i), quad sum z'_i=beta. $

The lower bounds sum to at most $(xi-rho)_+<=beta$, and the upper bounds sum to at least $min(beta,xi)=beta$. Each interval is nonempty since $e_i<=1$. All endpoints and the target are integral on multiplying by $A$, so make such a choice in those units. Fill the remaining pure counts with low rows of zero increment, to reach $R$ labels on each side.

#pagebreak()
== Searching the grandchildren

The larger pure head has $r$ free places at $rho$ and receives just these. The smaller has $r+1$ free places at $rho$ and one at $beta$ in the next layer. Its increments have total
$ xi+(r+1)rho-xi+beta=(r+1)rho+beta. $
They are individually at most $rho$ apart from $xi in [rho,1]$. Consequently their first $s$ terms in decreasing order total at most $s rho+beta$ for $1<=s<=r+1$, and their whole sum is correct. This is precisely majorization by the remaining layers. The last width in each saturated pure head already contains all layers through these break points, so the head can precede the additions in decreasing order. Both pure children are searchable by $cal(D)(p-1)$ at $2p-2$ tests.

In the mixed grandchild the head gains a saturated label, the one of increment $1=beta+rho$. Indeed the next place after $h-1$ receives both these layer contributions. Thus the head of size $h$ is majorized and saturated and is searchable by $cal(D)(p-1)$. Beyond it we have, in units of $beta$, $r$ ones and a single group of $r+1$ with deficits $z'_i/beta$ summing to 1. The rest are zeros. There are $h$ free places at parameters $(p,p-2)$ and the group costs $r=h/2$. Apply the last version of Lemma 6.2.

#result[
This proves searchability for the short head and finishes the one-extra-label case. All residual cases of §5 have now been treated.
]

// conclusion
#pagebreak()
= 13. The exact boundary

Assume the three finite assertions in Appendix A. We collect the quantifiers in the proof.

For every $p>=8$, start with any majorized list on at most $2^(p+1)$ labels for $2p$ tests. Pad and saturate as in §1, normalize as in §2 and consider the reverse pairs in §3. Sections 4 and 5 verify their cut condition except in the cases listed at the end of §5. In those cases §7 covers at most $R$ entries above 1. For more entries, §§10–11 cover $b>=2$ and §12 covers $b=1$. These latter constructions use the extension lemmas in §6 and the allocation estimates of §§7–9. The only recursive calls outside those lemmas are to strictly earlier $cal(D)(i)$.

Thus sufficiency holds at $2p$ tests, and the propagation in §1 proves $cal(D)(p)$. With the starting cases this proves $cal(D)(p)$ for all $p>=1$. For $k>=10$ take $p=floor(k/2)$, so that $k$ is either $2p$ or $2p+1$. The counterexample on one more label in #link(ref(13))[Theorem 4.1 of Karpelevitch] gives the reverse bound. This proves
$ B(k)=2^(floor(k/2)+1) quad (k>=10). $

== Eventual sufficiency

Let $K(n)$ be the least budget such that the criterion is sufficient on at most $n$ labels for every budget from then on. For $n>=63$ put $d=ceil(log_2 n)$. The formula just proved gives sufficiency at every budget from $2d-2>=10$. For $d>=7$ the preceding budget $2d-3$ has boundary $2^(d-1)<n$. For $d=6$ use the nine-test obstruction on 63 labels from #link(ref(24))[Karpelevitch’s Appendix A]. Hence
$ K(n)=2 ceil(log_2 n)-2 quad (n>=63). quad square $

#small[This deduction uses only an obstruction at nine tests. It does not depend on a matching converse at that budget.]

#pagebreak()
= Appendix A. Starting the induction

Here we supply the finite part of the proof, in increasing order $p=5,6,7$. It uses a common construction with a different sequence of masks at each size. In this appendix label positions run from $0$ through $N-1$, where $N=2^(p+1)$. Put $k=2p$, and write
$ g_i=F_k(i+1)-F_k(i)=sum_(j:i<2^j) binom(k,j). $
We need only decreasing lists of full total $F_k(N)$ as in §1.

== Reducing the real problem to blocks

The vertices of the polytope
$ y_0>=dots.c>=y_(N-1)>=0, quad sum_(i<s) y_i<=F_k(s), quad sum_i y_i=F_k(N) $
are among the lists obtained by averaging $g$ on consecutive blocks. We recall the argument of #link(ref(6))[Karpelevitch’s Lemma 2.3].

Mark every tight prefix, including 0 and $N$. If two adjacent entries across a tight internal boundary $s$ coincide, their common value is at least $g_(s-1)$ by the bound at $s-1$, and at most $g_s$ by that at $s+1$. Thus both neighbours of $s$ are tight.

Between consecutive marks $a<b$ the sum is prescribed. If the entries are nonconstant, the first and last constant runs in this block have no tie across its boundaries by the preceding observation. All entries are positive since the last is at least $g_(N-1)$. Increase the first run by a sufficiently small common amount and decrease the last run to compensate, or use the opposite changes. Both lists retain the order and all bounds since the interior prefixes are slack. Their midpoint is the original list, which therefore cannot be a vertex. At a vertex the entries on $[a,b)$ must consequently all be $(F_k(b)-F_k(a))/(b-a)$.

We show that a single network at each $p$ supports these averages for *every* choice of consecutive blocks. Convexity and then integral flow will give the required result.

#pagebreak()
== A schedule of centre choices

Write P for a pure reply and M for a mixed reply. At a word $u$ in these two letters, put $r=2p-|u|$ and let $d$ be the number of P letters. Maintain a partition into cells. Start at the empty word with all labels in one cell.

+ Stop if $r<=5$ or if $d>0$ and $r>=2(p-d)$.
+ Otherwise choose the binary mask specified below. Its bit $i$ indicates whether centre $i$ is in the current test, with bit zero the least significant.
+ For the P child split every cell by that bit into two cells, corresponding to the two pure replies. For the M child keep every cell unchanged. Recurse on the P child before the M child.

The partition simultaneously records the cells for all actual histories of the given type. Only the cell for the observed history is active when using the strategy. Each centre can follow a unique history of any fixed type until stopping, since a pure reply is determined by the centre.

To read the data below, first read $p$ and a memory length $m$. At each nonterminal node look up the key consisting of the first $min(m,|u|)$ letters of $u$, together with $d$. On its first occurrence read the next hexadecimal mask, of length $N/4$, and store it for this key. On a repeat reuse its mask. Start a new dictionary for each $p$.

== At a stop

The certificates check that there are $2^d$ cells, each of size $N/2^d$, at every node. A terminal is an actual history with its cell $I$ and remaining budget $r$. If $r<=5$ a majorized assignment there can be solved by Theorem 1.1. Otherwise $d>0$, $|I|=2^(p-d+1)$ and $r>=2(p-d)$, so an earlier $cal(D)(p-d)$ suffices. At support at most eight one can simply use Lemma A.1 of the same paper.

This explains why the finite checks can be carried out consecutively, with no circular appeal to a later case.

// blockproof
#pagebreak()
== Routing leaves to terminals

For every terminal $(I,r,d)$ make one layer for each $ell=0,...,r$. Its parameters and step location are
$ t=2^ell, quad w=binom(r,ell), quad H=2^(d+ell). $
It can give at most $w$ to each label of $I$ and at most $t w$ overall. Keep distinct histories separate, even when their cells agree. The sum of the layers at a terminal gives exactly the rank $F_r$ on its labels. Thus a feasible integral allocation assigns the leaves to histories with a searchable instance at each terminal.

To realize it, send each assigned leaf along its prescribed path, putting it on the centre’s side of each test for a pure reply and opposite for a mixed reply. At a pure node its centre’s bit is already the correct one because the label belongs to the prescribed cell. A leaf follows only one path, so there is no conflict of choices.

== The unaveraged allocation

In each layer put $w$ on precisely those labels in its cell with $i<H$. The certificate checks
$ |{i in I:i<H}|=min(t,|I|). $
This is the canonical allocation. To verify the resulting width at $i$, fix $j$ pure positions out of the $2p$ tests. Trace the resulting word of types up to its first stop. The label $i$ determines the unique terminal of this type to which it belongs. The remaining $ell=j-d$ pure positions can be chosen in $binom(r,ell)$ ways, all giving this same terminal. Conversely the layer with this value of $ell$ counts exactly those choices. Therefore the weights incident to $i$ with step location $2^j$ sum to $binom(2p,j)$.

Summing over $2^j>i$ gives the desired $g_i$. In the calculation we also check the contribution for every pair $(i,j)$ directly.

#pagebreak()
== Averaging one block

Fix $0<=a<b<=N$ and put $D=b-a$. The combined contribution from any step location outside the open interval $(a,b)$ is already constant on the block. Leave these layers alone. For a layer with $a<H<b$, keep its assignments outside the block and release those inside. There are
$ t'=|{i in I:a<=i<H}| $
released assignments of size $w$ each. Its total budget available for redistribution within the block is $t'w$. At step location 1 there is a single such layer, from the all-mixed initial history with $ell=0$. Its cell is the entire label set and $t=w=1$. If the block crosses 1, spread this one unit uniformly on it. We may therefore leave that location out of the flow calculation.

For all other interior locations the combined released amount is
$ J=sum_(j>=1:a<2^j<b) binom(2p,j)(2^j-a). $
The target per label from these locations is $J/D$. Check the following finite network with integer capacities.

#tab((2.2fr,.85fr),
 [*Arc*],[*Capacity*],
 [Source to each contributing layer],[$D t' w$],
 [Layer to each $i in I inter [a,b)$],[$D w$],
 [Each block label to the sink],[$J$]
)

The required flow is $D J$. If $J=0$ there is nothing to check. Otherwise divide any successful flow by $D$ to get the new allocations. These respect all released budgets and per-label capacities.

It is legitimate to combine layers with identical $(H,I)$ by adding their weights $w$. They have the same $t'$ and incident block labels. Divide the resulting fractional allocation in proportion to the original weights to recover a solution for the separate layers.

#pagebreak()
== Why the checks suffice

A partition into consecutive blocks has at most one block containing any given step location strictly inside it. Consequently the changes for different blocks use disjoint layers, and their reserved assignments do not interfere. Every partition is realized by one fractional flow in the original terminal network. The averaged vectors include all vertices, so the whole polytope is feasible by convexity.

Now use integrality once in the original layer network of §1 with the given integer widths. The resulting assignment is a legal search by the terminal argument. This is the point at which it matters that *all* block averages for the given size were supported by the same schedule of masks.

== Finite verification

#tab((.58fr,.7fr,.78fr,.72fr,.72fr,.9fr),
 [$p$],[$N$],[Masks],[Types],[Cells],[Blocks],
 [5],[64],[8],[9],[23],[1,364],
 [6],[128],[24],[25],[111],[5,460],
 [7],[256],[25],[80],[647],[21,844]
)

Types count stopping words in P and M. Cells count individual terminal histories. Blocks count all pairs $a<b$ for which $J>0$. All checks passed. The complete input follows. Two accompanying implementations verify it.

- #raw("blocks.cpp") uses signed 64-bit capacities and a level-graph maximum flow. It combines identical layers as just described and checks the 28,668 nontrivial blocks.
- #raw("replay.py") traces each label through its actual reply words. It keeps all layers separate, includes the step at 1 and checks the integer flow amounts returned by a second implementation. It has 104, 514 and 3,038 terminal layers and checks one additional block, $[0,2)$, at each size.

These checks use fixed input. The masks on the next two pages suffice to reproduce the finite argument without any search for schedules.

// appendix-masks
#pagebreak()
== Mask input for 64 and 128 labels

Each case starts with its two decimal parameters. Concatenate the data on this page and the next to obtain #raw("schedule.txt").

#let data = read("schedule.txt").trim().split("\n")
#let maskblock(start,end) = block(fill:rgb("#f3f6f8"),inset:10pt,width:100%)[
  #show raw: set text(size:10.7pt)
  #set par(leading:.31em)
  #raw(data.slice(start,end).join("\n"),block:true)
]
#maskblock(0,9)
#maskblock(9,34)

#pagebreak()
== Mask input for 256 labels

#maskblock(34,60)

== Reproducing the checks

In a directory containing the indicated files, run

#raw("c++ -std=c++17 -O3 blocks.cpp -o blocks\n./blocks < schedule.txt",block:true)

The optional second check uses Python with NumPy and SciPy.

#raw("python3 replay.py",block:true)

== Reference

Fedor Karpelevitch, #emph[Aigner’s majorization conjecture in quantitative group testing: counterexamples and eventual sufficiency for star forests], #link(src)[arXiv:2609.38284v2]. The question is #link(ask)[Conjecture 6.1 on page 18].

