#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:7pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Five rows above a power of two",number:"2611.09076",running:"Fixed shores",field:"Quantitative group testing",source:fixed,written:gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers")
#set text(size:13.8pt)
#set par(leading:.72em,spacing:.96em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.53em,below:.53em)
#let br = pagebreak

= Five rows above a power of two

One hidden item lies in each of two disjoint sets. Each test selects any subset of their union and reports how many hidden items it contains. Later selections may use earlier replies. For $H$ rows let $n(k,H)$ denote the largest searchable number of columns in $k$ tests. We determine all the lower terms for an infinite family in #link(fixed+"#page=8")[Karpelevitch, §5.2].

#result[
*Theorem.* Fix $d>=4$, $P=2^d$, $H=P+5$. For all integers $k>=5H^7$,
$ n(k,H)=2^k - F_d (k). $
Every optimum opens with a row split into four and $P+1$. One fixed finite tree of row cuts, ending in disjoint stars, attains this value throughout the interval. The bound on $k$ is sufficient. Section 19 improves it to 600 tests for 37 rows and gives three further explicit improvements.
]

Write $C_i (v)=binom(v,i)$, zero when $v<0$. For $r>=3$, put $R=2^r$ and
$ Q_r (k)=sum_(a=2)^4 C_r (k-R-a)+2 C_r (k-2R-3)+C_r (k-2R-4). $
Our formula is
$ F_d (k) &= 1+sum_(i=0)^(d-1) C_(i+1) (k-2^i)+sum_(a=1)^4 C_d (k-P-a) \
 &quad +12k-60+sum_(a=7)^9 C_2 (k-a)+2C_2 (k-11)+C_2 (k-12) \
 &quad +sum_(r=3)^(d-1) Q_r (k). $

== The first two polynomials
These are the coefficients of $C_i (k)$ in increasing order of $i$.

#tbl((auto,)*7,[Rows],[$0$],[$1$],[$2$],[$3$],[$4$],[$5$],
 [21],[22502],[$-4347$],[672],[$-75$],[5],[0],
 [37],[$-1939570$],[257538],[$-28262$],[2424],[$-147$],[5])

The first row agrees with the #link(gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers")[earlier finite proof], which already works from 126 tests. Here the same argument handles 37, 69, 133 and all subsequent sizes. A main difficulty is ruling out a first cut of three rows. It requires information about how many blocks remain nonsingletons after a further test.

#br()
= 1. What the answers share

A state consists of disjoint rectangular blocks. The pair of hidden items lies in one block and every pair in that block is possible. After any reply the surviving blocks again have disjoint row sets and disjoint column sets. We can always restrict a strategy to a subfamily of possibilities.

With $k$ tests left, each block of positive height and width $w$ has deficit $2^k-w>=0$. Fixing a row leaves at most two replies per test. Retain blocks of width zero and drop those of height zero. For heights $h_1,...,h_s$ write
$ H=sum_i h_i, quad e_i=h_i-1, quad c=sum_i e_i=H-s. $
A star has one row. A nonstar has positive excess $e_i$. The quantity to be bounded below is the sum $D$ of the $s$ deficits. In intermediate states $H$ need not have the special form on page 1.

== Counting a column piece once
Put $K=k-1$. In each block let the selected and unselected row counts be $p,q$, and let the two column pieces have widths $2^K-a,2^K-b$. The parent deficit is $a+b$. Each piece is used somewhere at positive height, so both deficits are nonnegative.

#tbl((auto,auto,auto),
 [Reply],[Pieces as (height, deficit)],[Retain for a lower bound],
 [2],[$(p,a)$],[Only if $q=0$],
 [0],[$(q,b)$],[Only if $p=0$],
 [1],[$(p,b), (q,a)$],[All])

Each deficit is now counted once. Thus we may add three lower bounds, one on the mixed child (reply 1) and one on each retained pure group. Call the unsplit blocks in the latter groups *old* blocks. If $I$ blocks split internally, the mixed profile has $s+I$ blocks and $H$ rows. The pure groups retain $s-I$ blocks altogether.

== Rank costs
Set $G_j (v)=sum_(2^i<j) C_i (v)$ for $i>=0$ in the sum, $L_u (v)=sum_(j=1)^u G_j (v)$, and $Delta f(v)=f(v)-f(v-1)$. By Pascal and the increase of $G_j$ with $j$,
$ Delta G_j (k)=G_(ceil(j/2)) (K), quad Delta L_u (k)=min_(a+b=u) (L_a (K)+L_b (K)). $
An even division up to one attains the minimum. Thus $u$ stars cost at least $L_u (k)$ by induction using the table, starting with at most one surviving edge at zero tests. Section 14 constructs equality.

#br()
= 2. A bound from the delayed ranks

For $k>=c$, define the delays and their sum of costs by
$ t_j=min(c,max(0,j-s+1)), quad B(H,s,k)=sum_(j=1)^H G_j (k-t_j). $
At $k<c$ use $B(s+k,s,k)$ instead. Empty lists cost zero. We prove $D>=B(H,s,k)$ by induction on $k$. If $k<c$ delete $c-k$ excess rows before arguing. At zero tests we have the star bound. At one test we may assume $c<=1$. For $s>=3$ the required $2s-3$ follows from at most three edges. The star cases are known. One two-row block has width at most one, and a pair of heights $(2,1)$ has total width at most two by counting edges.

For $k>=2$ and $1<=c<=k$, direct subtraction gives
$ B(H,s,k)=B(H,s+1,K)+Delta L_(s-1) (k). quad (1) $
If $I>=1$, the table and restriction to one row in each old block give
$ D>=B(H,s+I,K)+Delta L_(s-I) (k). $
This proves the claim for $I=1$. For $r=s+1,...,s+I-1$, put $R=H-r$, so $1<=R<=K$. Then
$ B(H,r+1,K)-B(H,r,K) \
 =sum_(n=0)^(R-1) Delta G_(r+n) (K-n)+Delta G_H (K-R+1) \
 >=2 Delta G_r (K)>=Delta G_r (k). $
Indeed $Delta G_r (v+1)<=2 Delta G_r (v)$ for $v>=1$, and the geometric weights $1,1/2,...,2^(1-R)$ with the last repeated sum to two. Adding the inequalities pays for the missing increments of $L$.

== When no block splits
Write $A,E$ for the pure totals, $a,b$ for their block counts and $x=A-a$, $y=E-b$. Then $x+y=c$. The mixed profile repeats, so we need
$ B(H,s,k)-B(H,s,K)<=B(A,a,K)+B(E,b,K). quad (2) $
In each profile cap its delays at $K$, calling these $d_j$. Form $J=sum_j Delta G_j (K+1-d_j)$ on the parent and let $V$ be the sum of $G_j (K-d_j)$ on the two pure groups. If $c<=K$, (2) says $J<=V$.

#br()
= 3. Proving the comparison without a split

If $c=K+1$ and $H>=4$, the left side of (2) is $J-1$. The last two ranks each lose $Delta G_j (1)=1$, and the deleted last row restores one. The right side is $V-1$ if $x=c$ or $y=c$, and $V$ otherwise. At $H=3$, $k=c=2$ the comparison is $2-1<=1$. The case $c=0$ is the star bound.

Fix $i>=0$ and $p=2^i$. At this level $J$ uses $C_i (K-d_j)$ at ranks $j>2p$, and $V$ uses it at ranks $j>p$. If $E<=p$, match every parent rank $j>2p$ to $j-E$ on the other side. Its delay cannot increase because
$ j-E-a+1=j-s-y+1. $
The case $A<=p$ is symmetric. Otherwise the numbers of terms agree. For $1<=u<=K$ write $f_r (u)=r+2-u$ if $u<=r$, zero otherwise. The counts of delays at least $u$ in these terms are
$ N=min(H-2p,f_c (u)), quad N_A=min(A-p,f_x (u)), quad N_E=min(E-p,f_y (u)). $
For $i=0$ the difference is zero. For $i>=1$ the contribution to $V-J$ is
$ sum_(u=1)^K (N-N_A-N_E) C_(i-1) (K-u). $
At $u>=2$, $f_c>=f_x+f_y$, so the count difference is nonnegative. At 1 a loss is possible only if $x,y>0$ and $a,b>=p+1$, since both full counts $x+1,y+1$ are needed to exceed $c+1$. In that event none of the three counts is capped at any $u$.

Such levels with $i>=1$ form an initial segment $1,...,z$. Their combined weights $w_u=sum_(i=1)^z C_(i-1) (K-u)$ satisfy $w_u>=2^(1-u)w_1$. Put $f=f_c-f_x-f_y$. Only $f(1)$ is negative. Since $sum_(u=1)^r f_r (u)2^(-u)=r$, we have
$ sum_(u=1)^c f(u)2^(1-u)=0. $
This proves $V>=J$ when $K>=c$. If $K=c-1$, omitting $f(c)=2$ costs at most $2^(2-c) w_1<=1$ since $w_1<=2^(K-1)$. Here $x,y>0$, so the boundary correction above covers the loss. This proves (2) and the bound $D>=B$.

#br()
= 4. A stronger bound for several nonstars

Fix a level $ℓ>=1$, put $p=2^ℓ$, $z=max(0,H-p)$, and set
$ T_ℓ (s,k)&=sum_(i=0)^(ℓ-1) (s-2^i)C_i (k), \
 U_ℓ (c,k)&=C_ℓ (k)-C_ℓ (k-c), \
 X_ℓ (H,s,k)&=T_ℓ (s,k)+U_ℓ (c,k)+z C_ℓ (k-c). $
First, $B>=X_ℓ$. At $k>=c$, replacing all ranks in $B$ by $G_p$ gives $s G_p (k)+U_ℓ (c,k)$. Indeed each increase of $c$ at fixed $s$ replaces one $G_p (v)$ by two $G_p (v-1)$, a gain of $C_(ℓ-1) (v-1)$. The replacement overcounts at most $p G_p (k)-L_p (k)$ on early ranks and loses at least $C_ℓ (k-c)$ per rank above $p$. This proves the comparison. For $k<c$ reduce $c$ to $k$ as before. The empty case is direct.

Let $n$ count the nonstars and $e=c-max_i e_i$ measure the excess outside a largest block. For an empty list take $e=0$. Define multisets $S_Z (c,e,n)$ for $Z<=min(z,5)$. Use the empty multiset for $Z<=2$ or $c=0$. In the table include a column only when its header holds. A subscript in brackets on an entry is an additional lower bound on $c$ for that entry.

#tbl((auto,auto,auto,auto,auto),
 [$Z$],[Always],[$e>=1$],[$e>=2$],[$e>=3$],
 [3],[$c$],[1],[],[],
 [4],[$c,c,(c-1)_([2])$],[$c,1_([3])$],[$2_([4])$],[],
 [5],[$c,c,c, (c-1)_([2]),$ #linebreak() $(c-1)_([2]), (c-2)_([3])$],
 [$c,(c-1)_([3]),1_([4])$],[$(c-1)_([4]),2_([5])$],[$3_([6])$])

*If $n>=3$, append one further $c$ in every displayed row.* Repetitions matter. For fixed $c$ each multiset increases by inclusion as $e,n$ increase.

#result[
*Lemma.* For every budget and every admissible $Z$,
$ D >= X_ℓ (H,s,k) + sum_(i in S_Z (c,e,n)) C_(ℓ-1) (k-i). quad (3) $
]
We prove the lemma by simultaneous induction on $k$. The arithmetic in §§5–7 is reproduced by #raw("gains.py").

#br()
= 5. The linear case and the induction step

For $ℓ=1$, $z>=3$ the base expression is
$ X_1=s-1+min(k,c)+(H-2)max(0,k-c). $
The required extra is the number of shifts at most $k$. Use the largest allowed $Z$ here. The rows are nondecreasing in value by the table, matching any removed shift with an equal or smaller one. For $k>=c$ the linear savings in $B$ over $X_1$ are $sum_(i=1)^(H-4) min(c,i)$. For $H>=9$ these suffice. At $c=1,2,3$ they are at least $5,9,12$, respectively, against at most $3,6,9$. At $c>=4$ they are at least 14 against at most 13. For $5<=H<=8$, $k>=c+3$, add the quadratic terms, worth at least $3(H-4)$. This suffices in each size by the table.

For $0<k<c$ reduce the comparison with $B$ to $s+k$ rows. If $s+k>=8$, the linear savings are at least $4,7,9$ for $k=1,2,>=3$. The bonus is at most $2,4,8$, respectively. Otherwise $s+k<=7$. If needed, reduce $c$ to $max(6,k+3)$ by removing excess from largest blocks. While reducing, $min(e,3)$ is unchanged. Indeed a tie for largest at total excess above six leaves at least three elsewhere even after the deletion. Only the shifts 1, 2 and 3 independent of $c$ can contribute in this reduction, so the required bound persists. The reduced number of rows is at most 12. At $k=0$ the result is immediate.

All remaining cases lie in $5<=H<=12$, $0<=k<=8$. Compute a lower bound on every list through 12 rows. At zero tests use $s$ minus one if a star occurs, $s$ otherwise. At each higher budget minimize the sum on the three lists in §1 at the preceding budget, over all row cuts. All 2,340 comparisons with (3) hold. The recurrence has 272 sorted lists including empty, and 5,327 distinct triples after interchanging pure groups.

== A convenient basis
For $ℓ>=2$ the bonus vanishes at $k=0$. For the step put $r=ℓ-1$, $b_i=C_r (K-i)$ and $a_i=C_(r-1) (K-i)=b_(i-1)-b_i$ for $i>=1$, also using $b_0=C_r (K)$. To prove $t b_c+sum_(i=1)^c d_i a_i>=0$, it suffices that $t>=0$ and all prefix sums of $d$ are nonnegative. This follows by summation by parts since the $a_i$ are nonnegative and nonincreasing.

#br()
= 6. The stronger bound with no split

When $I=0$, use (3) on the mixed child. The excesses in the two pure groups are $f<=g$, $f+g=c$, with row counts $A,E$ and block counts $a,b$. Choose $u,w>=0$ summing to $Z$, no larger respectively than $(A-p/2)_+$ and $(E-p/2)_+$. Such integers exist since $z>=Z>=3$. Use the induction hypothesis at level $r$ on both groups with these bonuses.

By Pascal, $Delta T_ℓ (s,k)=T_r (a,K)+T_r (b,K)$. After covering the rest of $Delta X_ℓ$, the two pure base expressions have at least
$ b_0-b_f-b_g+b_c+u(b_f-b_c)+w(b_g-b_c) quad (4) $
left over. Indeed the two actual top coefficients total at least $z$, and we have kept only $u,w$ in the two differences. To (4) add the sums of $a_i$ at the shifts in $S_u$ and $S_w$ of the pure groups. We must cover the sum of $a_i$ at the parent shifts $S_Z$.

If $f>=3$, put $A_3=a_1+a_2+a_3$, $B_3=a_(c-2)+a_(c-1)+a_c$. Then (4) alone is at least $A_3+(Z-1)B_3$. For the first four terms the minimum occurs at $f=3$, by monotonicity of the $a_i$. Each other difference covers $B_3$. This suffices by the table. In the largest case the target is at most $A_3+5a_c+4a_(c-1)+a_(c-2)$.

== The short check for $f=0,1,2$
For $f<=g<=9$ enumerate the two partitions of the excesses into positive parts, ignoring stars. Test all $u=0,...,Z$, with $w=Z-u$. The coefficient $d_i$ in (4) before adding and subtracting the shift multiplicities is
$ [i<=f]-[i>g]+u [i>f]+w [i>g]. $
Square brackets denote indicators. Check every prefix as in §5. For $g=9$ check also $d_4>=0$ after all adjustments.

This suffices for $g>9$. A partition of 9 realizes the same nonstar count capped at three and the same outside excess capped at three. For one part use $(9)$. For two use $(9-e',e')$ with $e'$ the capped value. For three or more use $(9-e',e'-1,1)$. These data also determine the capped parent statistics. Increasing $g$ now just inserts copies of $d_4$ between the early and late shifts.

#br()
= 7. The stronger bound when blocks split

Suppose $I>=1$. Let $x$ be the positive excesses left unsplit and $y$ the excesses of the $I$ split blocks, with sums $f,R$ respectively, $c=f+R$. Use (3) on the mixed reply and the two pure base bounds at level $r$. Subtracting the parent $X_ℓ$ from the mixed base and the two pure $T_r$ terms gives by Pascal
$ (I-1)b_0+(z-1)sum_(j=1)^(I-1)b_(c-j). $
Replace $z$ by $Z$. For $I>=Z-1$ this already covers the target $sum_(i in S_Z) b_(i-1)$. For $Z=5$, for example, three $b_0$ and four each at $c-1,c-2,c-3$ dominate the table, including the extra $c$.

For $1<=I<=Z-2$ add the following three contributions.
+ The mixed bonus uses $b_i$ at shifts for excess $c-I$, outside excess at least $c-I-max(max x,max y-1)$ and nonstar count at least $|x|+[R>I]$. Use $max emptyset=0$.
+ The pure terms beyond $T_r$ give at least $b_0-b_f+(Z-R-I)_+ b_f$. The pure excesses sum to $f$, so the two $U_r$ terms cover $b_0-b_f$ by decreasing increments. There are $H-R-I$ old rows.
+ When $Z=5$, $R+I=2$ and $f>0$, add $a_f$. The two pure top coefficients sum to at least three. If both groups have positive excess, shifting from $f$ to their actual excesses gains this much. If one has zero excess and positive top coefficient, it gives the same gain. Otherwise the other has coefficient at least three and supplies it by (3) at level $r$.

Use $b_j=b_c+sum_(i=j+1)^c a_i$ and subtract the target. For $f,R<=9$ test the coefficient of $b_c$ and all prefixes for every pair of partitions with $|y|=I$. At $f=9$ also test $d_4>=0$ and at $R=9$ test $d_(c-5)>=0$.

Larger $f$ reduces to 9 as in §6. For $R>9$ preserve $R-max y$ capped at $I+2$. For $I=1$ take $(9)$, for $I=2$ use $(9-v,v)$ and for $I=3$ use $(9-v,ceil(v/2),floor(v/2))$, with $v$ the capped value. This preserves both outside counts capped at three. Indeed each is the minimum of the excesses outside the largest old and largest split piece. Restoring $f$ inserts copies of $d_4$ before the breakpoint at $f$. Restoring $R$ inserts copies of $d_(c-5)$ after it, since all late $b$ indices are at least $c-5$. All checks pass. This proves (3).

#br()
= 8. Paying for an old four-row block

From now on $P=2^d$, $q=P/2$, $d>=4$, $H=P+5$. We study a mixed history detaching one singleton at a time. With $s$ blocks before such a step let $t=s-1$ be the number of old blocks, and $v$ the budget after that step.

At $t>=1$, if an old block has at least four rows, the old groups cost at least
$ Delta L_t (v+1)+lambda_t (v) \
 = min_(1<=j<=t) (B(j+3,j,v)+[j=1]+L_(t-j) (v)). quad (5) $
Indeed we may retain four rows there and one per other block. The unit at $j=1$ uses the four-row cost $2v-2=B(4,1,v)+1$. To see this lower bound, a split with at least three rows on one side costs at least $2 B(3,1,v-1)$ on the complementary column pieces. With a two-two split the mixed child is two pairs at $w=v-1$ tests. It costs at least $2w$ by induction. If neither pair splits add two units on the pure replies. If one splits use $1+B(4,3,w-1)=2w$ for $w>=2$. If both split use $L_4 (w-1)=2w+1$. At $w=1$ count edges.

Use (5) through $t=P-2$. For clarity let $W_j (v)=B(j+1,j,v)-L_j (v)$. Directly from the delays, with $h=floor(log_2 j)$,
$ W_j (v)=C_h (v-1+[j " is a power of two"]). $
More generally
$ B(j+a,j,v)-L_j (v)=sum_(i=0)^(a-1) W_(j+i) (v-i). quad (6) $

For $1<=t<=8$ substitution gives the following minima for $v>=10$. Repeated entries list a range of $t$.
#tbl((auto,auto,auto),[$t$],[$j$],[$lambda_t (v)$],
 [1–3],[1],[$2v-2$],[4–5],[1],[$3v-2$],
 [6],[2],[$C_2 (v)+1$],
 [7],[3],[$C_2 (v)+C_2 (v-3)$],
 [8],[4],[$C_2 (v)+C_2 (v-2)+C_2 (v-3)$])

#br()
= 9. Minimizing and summing the charges

For $R=2^r>=8$, $R<t<=2R$, $t<=P-2$, choose
$ j=max(R/2+1,t-R). $
To prove minimality in (5), the forward difference in $j$ of its objective is
$ sum_(i=0)^2 G_(ceil((j+i)/2)) (v-1-i)+G_(j+4) (v-3)-G_(t-j) (v)-[j=1]. $
This increases weakly in $j$. Expand $G_(t-j) (v)$ three times by Pascal. At the proposed $j$ the difference is nonnegative since $j>R/2$ and $t-j<=R$. At $j-1$ it is nonpositive. Indeed if $j=R/2+1$ then $t-j+1>R/2$ and $j+3<=R$. Otherwise $t-j+1=R+1$ and $j+3<=2R$. The rank functions are constant between successive powers, excluding the left endpoint. This proves the signs term by term.

By (6) we obtain
#tbl((auto,auto),
 [$t$],[$lambda_t (v)$],
 [$R+1,...,2R-3$],[$sum_(i=1)^3 C_(r-1) (v-i)$],
 [$2R-2$],[$C_r (v)$],
 [$2R-1$],[$C_r (v)+C_r (v-3)$],
 [$2R$],[$C_r (v)+C_r (v-2)+C_r (v-3)$])

At the end change the old block being retained. Write $b(v)=C_(d-1) (v)$. For these steps define $lambda_t$ by the specified choice in (6), plus $L_j (v)+L_(t-j) (v)-Delta L_t (v+1)$, without a minimum.

#tbl((auto,auto,auto,auto),
 [$t$],[Old height $a+1$],[$j$],[$lambda_t (v)$],
 [$P-1$],[3],[$q-1$],[$b(v)$],
 [$P$],[3],[$q$],[$b(v)+b(v-2)$],
 [$P+1$],[2],[$q+1$],[$b(v-1)$],
 [$P+2$],[2],[$q+1$],[$b(v-1)$],
 [$P+3$],[Stars],[Balanced],[0])

At the final step use just $Delta L_t (v+1)$. Define the remaining correction
$ Z_s (k)=sum_(t=s-1)^(P+2) lambda_t (k+s-t-2) quad (s>=2). $
Thus $Z_s (k)=lambda_(s-1) (K)+Z_(s+1) (K)$.

#br()
= 10. The candidate and its size

The proposed root cost is $B(H,1,k)+Z_2 (k-1)$. The first term is the first line of $F_d$ by summing each binomial level in the ranks. Indeed each level $i=0,...,d$ gives
$ C_(i+1) (k-2^i)-C_(i+1) (k-H+1)+C_i (k-H+1). $
In $Z_2 (k-1)$ evaluate $lambda_t$ at $v=k-t-1$. The first eight terms give the second line of $F_d$. For each $R=2^r>=8$, the range $R+1,...,2R-3$ contributes
$ sum_(i=1)^3 (C_r (k-R-1-i)-C_r (k-2R+2-i)). $
The last three entries of that range's table cancel the subtracted terms and add $2 C_r (k-2R-3)+C_r (k-2R-4)$. For $R=q$, use the ordinary entry at $P-2$ and the final four nonzero entries instead. The sum is identical. This proves the formula on page 1.

Two consequences for $q+2<=s<=P-1$, $c=H-s>=6$, are
$ Z_s (k)&=b(k-1)+b(k-2)+b(k-3)+2b(k-c+1)+b(k-c), \
 B(H,s,k)-X_d (H,s,k)&=3b(k-c)+2b(k-c+1)+b(k-c+2). $
The first follows by the same telescoping. In the second the first $q$ ranks are unshifted, the next $q$ use $G_P$, and the top five delays are $c-3,c-2,c-1,c,c$. For every $2<=s<=q+1$, $Z_s$ still has coefficient six at degree $d-1$ in the binomial basis, since the earlier charges have lower degree. For any $s$ with $c>=3$, $B-X_d$ has coefficient six at degree $d-1$, since only the top five delays affect this comparison.

== A uniform convention for polynomial comparisons
Put $L=H^7$. In §§11–12 positive leading coefficient implies positivity throughout $k>=L$ for the particular differences there. Here are details to make the threshold effective. Work in $k$, or in $K=k-1$ for a first difference. A sum of $M$ signed terms $C_i (k-j)$, $0<=j<=H+2$, of degree at most $r<=d$ with positive total coefficient at $r$ is at least
$ C_r (k)-M(H+3) C_(r-1) (k) $
for $r>=1$, by Pascal. At $r=0$ the assertion is immediate.

#br()
= 11. Necessity on the mixed history

To finish the numerical convention, $B$ and $L_u$ with at most $H$ rows use at most $H(d+1)$ terms each. An $X$ with its shifts uses at most $2H(d+1)+13$. The simplified tables for any $Z_s$ use at most $20H$ terms, writing the small linear functions in binomials. All comparisons below start with at most $32H^2$ terms, with shifts between zero and $H+2$ using the indicated variable. For first differences use Pascal before counting. If the top degree cancels once, replace each top term using
$ C_i (k-j)=C_i (k)-sum_(a=1)^j C_(i-1) (k-a). $
Thus $M<=32H^2(H+3)$ suffices. No comparison uses two successive cancellations. For $k>=L-1$, $(k-d+1)/d>32H^2(H+3)^2$ because $H>=21$ and $d<=H$. This proves the stated sign rule. In particular $0<=Z_s (k)<=7 C_(d-1) (k)$ in the range of $s$ under consideration.

#result[
*Claim.* If $c>=6$ and the excess outside a largest block is $e>=3$, then
$ D>= B(H,s,k)+Z_s (k) quad "for" k>=4L. quad (7) $
]

For $s>=q+2$, apply (3) with $Z=5$ and the identities in §10. For $s<=q+1$ and at least three nonstars, (3) adds thirteen terms in degree $d-1$ above $X_d$, while the right side of (7) adds twelve. These cases work for $k>=L$.

It remains to propagate the estimate when $s<=q+1$ and there are exactly two nonstars, both with at least four rows. Here $c>=q+4$. In this argument take steps only while $k>L$.
+ If both split, the mixed $B(H,s+2,K)$ alone gains five units in degree $d-1$ over $B(H,s,k)$, since the top five arguments each increase by one. At least two nonstars survive and the mixed excess is at least six. Thus (3) supplies at least three more units above mixed $B$, strictly beating six.
+ If one splits, the other old block has at least four rows. When $e>=3$ persists on mixed, (5), (1) and the recurrence for $Z_s$ give the desired propagation. We can continue on that mixed child.

#br()
= 12. The cost of additional tests

If one block splits and the outside excess falls below three, it falls to two. The largest remaining block is unsplit, since outside any piece of the split block there are still at least three excess rows. Its height is $c-2>=q+2$. Restrict it to $q+2$ rows for two units of pure cost in degree $d-1$ by $B$. Mixed (3) gives at least eleven above $X_d$, hence five above mixed $B$. By (1) mixed $B$ differs from the parent $B$ only by $Delta L_(s-1)$, of degree at most $d-2$. Thus this case gives at least seven against six.

== The cost of delaying a split
For $I=0$ let $A,E$ and $a,b'$ be the two pure row and block counts, $f=A-a$, $g=E-b'$. Put
$ J=B(A,a,K)+B(E,b',K)-Delta B(H,s,k), $
where $Delta$ takes the first difference in the budget. We have
$ J-Delta Z_s (k)>= C_(d-2) (K). quad (8) $
Indeed, if one pure size exceeds $P$, $J$ has positive leading term of degree $d$. If both are at most $P$ but one is below $q$, the other is above $q+5$, giving a positive leading term in degree $d-1$.

Otherwise write $A=q+u$, $E=q+w$, $u+w=5$. Both pure groups have a nonstar, since $s<=q+1$ and there are two nonstars. Hence $f,g>=3$. Degree $d-1$ cancels in $J$. Its coefficient at degree $d-2$ is at least $5c-6-f u-g w>=9$. Indeed the unshifted counts cancel since $(A-q/2)+(E-q/2)=H-q$. The top parent delays sum to $5c-6$, and the pure delays are at most $f,g$. Finally $5c-f u-g w=w f+u g>=15$. The coefficient in $Delta Z_s$ is six, proving (8) by §10.

Follow mixed from budget $k>=4L$ until a settled case or budget $L$. Each split that continues increases $s$, so there are at most $q$ such steps. At $L$ we still have $B$. The accumulated gains from (8) are at least $(3L-q) C_(d-2) (L)>=7 C_(d-1) (L)$, covering the missing $Z_s (L)$. This proves (7).

#br()
= 13. Why the first split must be four

Take $k>=5L$. Let $j$ be the smaller row count in the first cut. The larger part occurs on complementary column pieces, costing at least $2B(H-j,1,K)$. For $j<=2$ this beats the target in degree $d$. For $j>=4$ use (7) on the mixed list with two blocks and (1), giving $B(H,1,k)+Z_2 (K)=F_d (k)$.

If $j>=5$ this comparison is strict. Apply the first step of §§11–12 on mixed. Splitting both blocks or delaying gives strict gain, with (7) still available at the next budget. When just one splits, the old block has at least five rows. Its cost $B(5,1,k-2)$ has degree two and strictly exceeds the four-row charge $2(k-2)-2$. 

== Ruling out three
For $j=3$ take one more test on $(P+2,3)$. Write $u$ for the smaller count in the cut on the big block and $v=k-2$. The following cases exhaust the choices.
+ If $u=0$, the pure group contains the old big block. Its contribution in degree $d$ is two in addition to the five on mixed.
+ If both split, mixed has at least two nonstars. As in §11 its rank gain of five and at least three further units from (3) beat the correction of six.
+ If only the big block splits and $u>=2$, the excess outside a largest block on mixed is $(u-1)+2>=3$. Use (7) there. There are three nonstars, so (3) gives a strict gain. The mixed profile has $s=3$ and $c=P+2$, hence its bound in degree $d-1$ is seven above $B$. By (1) this $B$ equals $B(H,1,k)$.
+ If only the big block splits and $u=1$, keep the $P+1$ and three parts on mixed. Both opposite pieces occur with the respective heights on pure replies. Restrict to each separately, even if on the same answer. The sum is at least
$ B(P+4,2,v)+B(P+1,1,v)+B(3,1,v). $
The degree-$d$ terms agree with the target. At degree $d-1$ the first two coefficients are $q-4P-9$ and $q-P-1$, against $q-5P-3$ for the target. The margin $q-7$ is positive. This finishes necessity.

#br()
= 14. Constructing the old groups

The retained pieces in §1 have a second use. Assign their deficits first. Add the two piece deficits to recover each parent deficit. We must then check that each *omitted* piece fits alongside the retained ones on its pure reply. Its deficit is already fixed by the opposite mixed piece. A surplus can always be discarded by restricting columns.

== Stars and a pair
A canonical list of $m$ stars has deficits $G_1 (v),...,G_m (v)$. Split its rows by odd and even ranks. Give star $i$ deficit $G_i (v-1)$ on mixed and $G_(ceil(i/2)) (v-1)$ on pure. The lists are canonical by Pascal and at zero tests there is at most one edge. Conversely a star placed after $m$ canonical slots fits with any deficit at least $G_(m+1)$ at the same budget.

We need groups with $l$ old stars of exactly these canonical deficits and one block of height two, three or four. For a pair split it at once. The old stars occupy the first $l$ ranks on mixed, and are divided evenly with canonical ranks on the pure replies. Give the two new singleton pieces the final two mixed ranks. Each pays for the extra singleton on the opposite pure reply by putting the lower of the two charges with the smaller group. Thus the extra cost for the pair is
$ G_(l+1) (v-1)+G_(l+2) (v-1). $
This gives $B(l+2,l+1,v)$ by (1). In all these constructions divide the original stars by alternating ranks on each step, so their pure and final mixed charges add to exactly their original canonical values.

== A triple
Detach a singleton, then split the pair on mixed. At $v-2$ keep the original stars first, give the detached singleton rank $l+2$, and give the pair rows ranks $l+1,l+3$. In the second test divide the $l+1$ old stars evenly on pure, placing the detached star last on a larger side. Both extra singletons fit as above.

In the first test put the extra pair with $m=floor(l/2)$ original stars. Its inherited deficit is $G_(l+2)+G_(ceil((l+1)/2))$ at $v-2$, covering $G_(m+1)+G_(m+2)$. The opposite extra singleton inherits $G_(l+1)+G_(l+3)$ there, covering $G_(ceil(l/2)+1) (v-1)$ by Pascal. This proves equality in $B(l+3,l+1,v)$ by (1) twice.

#br()
= 15. Four rows with stars

Now write $j=l+1>=2$ and detach singletons $A,B$ in succession from the four, then split the remaining pair. These three steps follow mixed. Set $w=v-3$. Use the first $j-1$ terminal ranks for the original stars. Assign ranks $j,j+1$ to the pair rows, $j+2$ to $B$, $j+3$ to $A$.

Before each test divide the available old stars evenly on pure with canonical charges. In the second test $A$ goes last on a larger side. In the third test $A$ is last on a larger side and $B$ last on the other. At $j=2$ reverse their roles on this third test. All unlabelled $G$ terms on this page are evaluated at $w$.

== The last two cuts
At the last cut the two new singleton pieces fit after the old groups, as their charges have ranks $j,j+1$. In the second cut put the extra pair with $r=floor(j/2)$ old stars and put the extra singleton with $s'=ceil(j/2)$. The singleton inherits $G_j+G_(j+1)$, at least $G_(s'+1) (w+1)$. The pair needs $G_(r+1)+G_(r+2)$.
+ At odd $j$, $B$ supplies $G_(j+2)+G_(r+1)$, which suffices.
+ At even $j>=4$, $B$ supplies $G_(2r+2)+G_r$. If $r+1$ is a power of two, $G_r=G_(r+1)$. Otherwise $G_(2r+2)$ has higher degree than $G_(r+2)$ and suffices by the sign estimate. At $j=2$ the assignment gives $G_4+G_2$, as required.

== The first cut
Put the extra triple with $m=floor((j-1)/2)$ stars. By §14 it needs
$ G_(m+1)+G_(m+2)+G_(m+3)+G_(ceil((m+1)/2)). $
At odd $j=2m+1$ the charge on $A$ is
$ G_(2m+4)+2G_(m+1)+G_(ceil((m+1)/2)). $
This suffices. If $m+2$ is a power of two, $G_(m+1)=G_(m+2)$ as $m>=1$. Otherwise the first term has higher degree than $G_(m+3)$.

#br()
= 16. Completing the local constructions

At even $j=2m+2>=4$ the first-cut triple receives
$ G_(2m+5)+G_(m+2)+G_(m+1)+G_(ceil((m+1)/2)), $
again enough. At $j=2$ the term $G_5$ alone covers the required linear charge. The extra singleton on the other side of the first cut inherits at least $G_(j+2)$ from $B$. This has higher degree than $G_(ceil((j-1)/2)+1) (w+2)$, the required charge. All strict degree comparisons here involve only sums of ranks with shifts at most three, and hold at budgets at least $L$ by §10.

This verifies every shared piece. The total equals $B(j+3,j,v)$ by (1) three times. Each old group strategy reaches canonical lists, or restrictions of them, after at most three tests on every reply history.

== Four rows alone
To realize $2v-2$, split into two pairs. On mixed at $t=v-1$ give one pair deficit $t-1$ and the other $t+1$. These charges each cover a pure pair. In that child split the first pair into two stars of deficits $0,t-1$. The second pair remains, with deficit $t$ there and 1 on its pure reply.

That pure pair is accompanied by the extra singleton of deficit $t-1$. This fits at $t-1$ tests. Split the pair into charges 0 and 1, put the old star's entire deficit on mixed, and let charge 1 accompany it on pure. Mixed now has canonical charges $0,1,t-1$.

On the main mixed history split the remaining pair. Put one old star on each pure side with zero charge. The final mixed list at $t-2$ has charges $0,t-1$ from the old stars and $1,t-1$ from the pair, a permutation of the canonical four. Both pure extras fit. This proves the four-row assertion used in (5), including the finite pattern.

== Extending a pure reply
Suppose one extra block is to accompany an old group whose row total together with that block is at most $P$. A deficit at least $P G_P (k)$ on the extra block suffices. Label its rows by distinct $d$-bit words. Partition its columns among all $P$ words with piece deficits as equal as possible. For $d$ tests select rows and columns by consecutive bits, at the same time running the old strategy.

#br()
= 17. The main construction

Given a surviving extra row, subtracting its bits from the replies determines at most one column label. Distinct surviving rows give distinct labels. Each new star has deficit at least $G_P (k)$, so all fit after the surviving canonical list of old stars. Indeed $d>=4$, so the old strategy has already reached such a list. This proves the extension rule.

== Reserving charge in the terminal stars
At $w=k-H+1$ we will have $H$ stars. We need their total charge to be exactly $L_H (w)$, with at least $P G_P (k)$ on *each* star. For $N=2P H$ steps on the mixed history divide the stars between the two pure replies in groups of $q+2,q+3$ and pay canonical ranks there. Rotate the last rank of the larger group through every star. End on mixed with canonical ranks at $w-N$. Reserve two ranks above $P$ for descendants of the original four rows. The identity for $Delta L_H$ gives the stated total by backward addition.

Each star receives at least $2P G_P (w-N)>=P G_P (k)$. For $i<=d$, the product formula gives $frac(C_i (k-a), C_i (k))>=1-i a/(k-i+1)$ for $0<=a<=3H^2$ here, so the ratio exceeds one half.

== The sequence of cuts
Open with four and $P+1$. On each subsequent mixed step let $s$ be the block count and $t=s-1$. Detach a singleton from the larger nonstar (either at a tie). If the other nonstar exists, put it and $j-1$ old stars on the singleton side, using §§8–9. The other old stars go opposite. Use §§14–16 on the old groups. The successive nonsingleton heights are
$ (P+1,4), (P,4), ..., (4,4), (4,3), (3,3), (3,2), (2,2), (2). $
On the last split divide the old stars evenly.

For $2<=s<=P-1$ the two pure sizes are $j+4$ and $P+1-j$, both at most $P$ since $j<=q$. For the last five cuts this follows directly from the table in §9 and $q>=8$. Every extra block inherits at least one terminal star charge from its opposite mixed piece. Thus §16 applies throughout after the opening. The final stars and the old charges total exactly $F_d (k)$ by (1) and §10.

#br()
= 18. The two pure replies at the root

The four-row reply receives at least $P G_P (k)$ from the opposite mixed part. The $P+1$ reply receives at least $2G_(P+1) (w-N)$ from the two reserved ranks. We verify that this pays for a strategy on $P+1$ rows.

At budget $k-1$ detach one singleton repeatedly for $P$ steps along mixed, balancing all old stars on each step. End with $P+1$ stars and use the rotation in §17 with groups of $q$ and $q+1$, for $2P(P+1)$ steps. The same rank ratio bound gives at least $P G_P (k)$ per star. All pure sizes are at most $P$. The extension rule works even on the first cut. The total is $B(P+1,1,k-1)$ by (1). Only one rank here is above $P$, so
$ B(P+1,1,k-1)<= C_d (k)+ (P+1) G_P (k) < 2 G_(P+1) (w-N). $
Indeed $C_d (w-N)>= (3/4) C_d (k)$ by the product estimate and $G_P (k)<=d C_(d-1) (k)$.

== Capacities and the fixed tree
All backward additions are legitimate. Before reaching canonical lists the depth on any branch is at most $3H^2$. The total deficit at the root is bounded by $2H^2 (d+1) k^d$, by the at most $H$ main steps with at most $H$ charged rows each and the terminal rank sum. Individual charges do not increase on passing to a piece. For $k>=5H^7$ this bound is below $2^(k/2)<=2^(k-3H^2)$. For instance use $log_2 k<=sqrt(k)$ and $(d+4)sqrt(k)<=k/2$. Thus all widths are legal. Restrictions to smaller widths leave the row choices valid, even at zero width.

Every row choice, rank order and rotation can be fixed as a function of $d$ and the preceding replies. Only the column counts change with $k$. This proves the theorem, including the fixed-pattern assertion.

== Reproduction
Run #raw("python3 -B gains.py") for all finite cases of (3). Run #raw("python3 -B formula.py --degree 5") for the 37-row coefficients. The universal proof is complete. Sections 19–21 give earlier starts in four sizes using #raw("checks.py"). Section 22 gives the transfer result.

#br()
= 19. Four earlier starting budgets

The polynomial comparisons can be checked directly for particular $d$, avoiding the coarse threshold in §10. Here $K_0$ is a sufficient starting budget for equality and the forced split. The column marked “lower” is a sufficient start for the lower bound on deficit with strict exclusions for every other opening.

#tbl((auto,)*6,
 [Rows],[Base $l$],[Lower],[$K_0$],[Rotation $N$],[Comparisons],
 [37],[381],[490],[600],[160],[3,513],
 [69],[2,174],[2,632],[2,700],[440],[24,937],
 [133],[12,288],[14,358],[15,000],[1,500],[187,081],
 [261],[65,536],[74,786],[75,000],[6,300],[1,447,305])

#result[
For instance the exact width at 37 rows and 600 tests is
$ 2^600 - 2" "482" "330" "084" "280. $
Every optimum divides the rows into 33 and four.
]

For a polynomial of degree at most $d$, take values at $l,...,l+d$ and their initial forward differences of orders zero through $d$. Nonnegative entries imply nonnegativity at all integers $l+x$, $x>=0$, by expansion in $C_i (x)$. For strict comparisons the constant must also be positive. The script #raw("checks.py") forms the candidate $Y_s=B+Z_s$ directly by backward addition, starting with the terminal stars. It checks equality with the root formula and the mixed bound in the large-$s$ range, and checks every minimizer used in (5).

Apply the test at $k=l+x$ for the three-nonstar bound when $s>=3$. For steps starting at $k=l+1+x$ check both splits and the lost-excess case of §12. For no split enumerate $a=0,...,s$ and $f=0,3,...,c-3,c$, requiring enough blocks on both sides to contain the two nonstars. The stronger version of (8) with $4C_(d-2)(K)$ holds in all cases. For the opening comparisons use $k=l+2+x$.

Let $E=max_(2<=s<=q+1) Z_s(l)$. After at most $q$ steps with no gain among the steps leading down to $l$, the guaranteed surplus from budget $m$ is at least $4(C_(d-1)(m-q)-C_(d-1)(l))$. Indeed discard the largest $q$ increments. The “lower” column uses the first $m>=l+q$ for which this covers $E$, plus two for the opening and strictness.

#br()
= 20. Smaller charges for pure replies

We keep the row pattern from §17 and the local strategies of §§14–16. For $v>=K_0-H$ the script checks all their charge comparisons by forward differences. We explain two savings that shorten the final rotation.

== A block beside canonical stars
At a step with $s$ blocks let $v=k-s$ be the next budget. The detached row will inherit the deficit needed by the remaining block on a pure reply. Suppose that block has $b$ rows and is beside $m$ canonical stars, $m+b<=P$. If $b=1$ charge $G_(m+1) (v)$. Otherwise put $f=ceil(log_2 b)$ and $u=min(b,(m+b-q)_+)$. The following charge suffices.
$ 2^f G_q (v-f)+u C_(d-1) (v-f). $
Use $f$-bit row and column labels as in §16. Choose row labels in complementary pairs with one extra label if needed. Each bit divides the rows evenly up to one. While all previous replies have been mixed, put the larger half of the old stars opposite the larger half of the new rows if both are odd.

After any first pure reply there are at most $q$ rows left. Thus charge $G_q$ to every column label. After only mixed replies there are $m$ old stars and $b$ new ones on distinct complementary labels. Raise $u$ of those new labels to charge $G_P$. The resulting list fits the canonical ranks, including when $m>=q$. The opposite extra singleton accompanying the old nonstar always fits with $8G_P (k)$, by three simultaneous bits, since every old strategy reaches canonical restrictions within three steps.

== The large pure reply at the opening
On $P+1$ rows use $d+1$ bits and complementary pairs plus one extra row label. Evaluate the following ranks at $k-d-2$. The root charge required is at most
$ R_0=G_(P+1)+(q+d+1)G_P+(2P-2-q-d)G_q. $
Start all $2P$ labels at $G_q$. On the all-mixed path raise one to $G_(P+1)$ and $q$ others to $G_P$ among the surviving labels. With two or more pure replies at most $2^(d-1)=q$ rows survive. With exactly one, only the larger side of each bit can have $q+1$ survivors. If necessary raise a label in each such list to $G_P$. This takes at most $d+1$ more raises and proves the bound.

#br()
= 21. An integer certificate for the rotation

Number the $P+1$ original rows $0,...,P$ and the four others $P+1,...,P+4$. At every step detach the lowest number in the larger surviving group, keeping the current group on a tie. The two last rows are $P$ and $P+4$. Every remaining piece of either group contains its last row. It suffices for those rows to pay $8G_P (k)$ each. Every detached row must pay the first charge of §20 for its own step. Write these $H$ requirements as $A_i (k)$.

After $H-1$ tests set $w=k-H+1$. Rotate for $N$ steps, with pure sizes $q+2,q+3$. At step $t=1,...,N$ there are exactly five ranks above $q$ across the two groups. We can assign them to any five distinct stars, two in one group and three in the other. They pay $G_P (w-t)$ each. At the end put the five rows numbered $P,...,P+4$ in the five ranks above $P$. Each then pays $G_(P+1) (w-N)$.

== Choosing and checking the schedule
The program chooses the five slots at each step once, at $k=K_0$. Start with the five terminal payments. For the original four rows increase each target if necessary to $ceil(R_0/4)$. Repeatedly select the five rows with the largest target minus accumulated payment, breaking ties by smaller index. Credit just their five guaranteed payments. All ignored ranks are still used in the strategy and contribute nonnegative charges.

Now hold the schedule fixed. Write $T_i (k)$ for the credited payments at any budget. The checker proves
$ T_i (k)>=A_i (k) quad (0<=i<H), quad sum_(i=P+1)^(P+4) T_i (k)>=R_0 $
by nonnegative forward differences at $K_0$. The last comparison uses the sum, so no rounding function occurs in the polynomial check. The $P+1$ reply receives all four payments. The small reply inherits at least the charge on row $P$.

The certificates satisfy $K_0>=2(H+N+d+1)$ and $K_0>=4(d+4)^2$. Thus the same capacity estimate as in §18 applies. This proves the stated intervals. Run #raw("python3 -B gains.py") and #raw("python3 -B checks.py") with Python 3.9 or newer. The optional argument #raw("5") to the latter checks just the 37-row specialization.

#br()
= 22. Moving one item to the other side

#result[
*Corollary.* In all the intervals proved here, $n(k,H-1)>=n(k,H)+1$. Thus if $n>=H$ and $n times H$ is searchable in $k$ tests, then $(n+1) times (H-1)$ is searchable in $k$ tests. This gives a range of #link(paper+"#page=9")[Karpelevitch's Conjecture 5.1].
]

The proof uses slack on a particular column piece. Delete the very first row detached from the $P+1$ group. At the opening select the four-row group. On the next test after a mixed reply, the original strategy selects the first detached row and the old four rows. Write $a$ for the deficit inherited on mixed by that detached row, and $b$ for the deficit of the remaining $P$ rows. At the root the selected columns therefore have deficit $a+b$.

After deletion, the column piece with charge $a$ at that second test is needed only in the pure reply with $P$ rows. In the uniform construction replace $a$ by $a'=P G_P (k-2-d)$. This rectangle is feasible by distinct $d$-bit labels for its rows and equal column charges at the leaves. The original $a$ is at least $P G_P (k)$, strictly larger. Keep the piece with charge $b$ unchanged.

Increase the selected width at the opening by $a-a'$. This supplies the new columns on the second test. At the root the pure four-row reply can still be handled because $b$ alone covers $2(k-1)-2$ by the terminal charge. The other pure reply just loses a row. Every other affected reply is a restriction of the original strategy. The same argument applies to §19 with $a'=A_0 (k)$ from §20 and $a>=T_0 (k)$. The script checks that $T_0 (K_0+x)-A_0 (K_0+x)$ has nonnegative binomial coefficients with a positive constant for all four sizes.

== A numerical opening
For 37 rows and 600 tests, #raw("opening.py") assigns *every* rank, then adds charges backwards. It obtains an optimal test selecting four rows and
$ 2^599 - 1" "710" "963" "762" "104 " columns." $
The unselected column deficit is $771" "366" "322" "176$. Deleting the row as above permits at least $1" "507" "207" "331$ additional columns. The script checks 16,512 row and column label pairs in this replay. Use #raw("python3 -B verify.py") to reproduce all four replays and both parts of the proof.

