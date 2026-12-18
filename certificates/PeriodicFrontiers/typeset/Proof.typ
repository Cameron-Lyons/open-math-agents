#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:7pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Exact search with 24 and 25 rows",number:"2611.09076",running:"24 and 25 rows",field:"Quantitative group testing",source:fixed,written:gh+"e451b2090f1e4d2414b0c4b74f1eb3d6e6517d3e/certificates/WeightedFrontiers")
#set text(size:14.4pt)
#set par(leading:.70em,spacing:.92em)
#show raw: set text(size:10.5pt)
#show math.equation.where(block:true): set block(above:.50em,below:.50em)
#let br = pagebreak

= Exact search with 24 and 25 rows

One item is hidden in each of two disjoint sets of sizes $H$ and $n$. A test selects any subset of their union and reports how many hidden items it contains. Later tests may depend on earlier replies. Let $n(k,H)$ be the largest width $n$ for which $k$ tests always suffice to identify the pair. Write
$ D_H (k)=2^k-n(k,H), quad C_i=binom(k,i), $
and let $[P] in {0,1}$ denote the indicator of a condition $P$.

#result[
*Theorem 1.* For every integer $k>=97$, the exact deficits at 24 and 25 rows are
$ D_24 (k) &= 8C_4 -126C_3 +1167C_2 -7659k +39821 - floor(k/2), \
  D_25 (k) &= 9C_4 -143C_3 +1330C_2 -8724k +45295 - floor(k/6) - [k equiv 4 thin (mod 6)]. $
Every optimal first test splits the rows $17+7$ and $17+8$, respectively, up to complementing the test. For each height a single finite tree of initial row choices suffices throughout $k>=97$.
]

At 400 tests the maximum width is $2^400 - 7,162,085,021$ for 24 rows and $2^400 - 8,045,436,328$ for 25 rows. Unlike heights 17 through 23, periodic linear and constant corrections survive in the exact formulas: three occurrences of a parity-sensitive seven-row subproblem produce period two at 24 rows, while combining an eight-row subproblem with parity rounding produces period six at 25 rows.

#result[
*Theorem 2.* For $H in {24,25,26}$ and $k>=97$,
$ n(k,H-1) >= n(k,H) + 1. $
]

These resolve the 24- and 25-row fixed-shore questions of #link(fixed+"#page=8")[Karpelevitch, §5.2] and extend the verified large-budget cases of #link(paper+"#page=9")[his antidiagonal transfer conjecture] through 26 rows. All comparisons in the proof and checker use exact integers.

#br()
= 1. States and test replies

A block of positive height $r$ consists of $r$ rows and $ell$ columns, every pair in their product being a candidate. A state is a finite list of blocks with pairwise disjoint row sets and pairwise disjoint column sets. Empty blocks of width zero may be retained for bookkeeping.

At budget $t$, fixing any row leaves at most $2^t$ distinguishable outcomes, so every searchable block satisfies $ell<=2^t$. We call $d=2^t-ell>=0$ the block's deficit. Deleting rows, columns, or entire blocks from a searchable state leaves a searchable state.

Put $s=t-1$. When a test selects $x$ rows and $2^s-u$ columns of an $r$-row block, leaving $y=r-x$ unselected rows and $2^s-v$ unselected columns, each oracle reply leaves disjoint blocks written as (height, deficit) with zero-height blocks omitted:

#tbl((auto,auto,auto),
  [Reply],[Blocks],[Column pieces used],
  [2],[$(x,u)$],[Selected],
  [0],[$(y,v)$],[Other],
  [1],[$(x,v), (y,u)$],[Both when $x y > 0$])

Reply 1 is the mixed reply; replies 0 and 2 are the pure replies. Every column piece appears on at least one reply opposite positive height, so $u,v>=0$ and the parent deficit equals $u+v$. Any strategy that identifies the pair early may be padded with dummy tests to budget $t$.

== Shared column pieces across replies

Whenever $x y>0$, the selected deficit $u$ appears opposite $x$ rows on reply 2 and opposite $y$ rows on reply 1, while $v$ appears opposite $y$ rows on reply 0 and $x$ rows on reply 1. Assigning nonnegative integer weights to occurrences across the three replies tracks shared pieces without double counting.

#br()
= 2. The endpoint of a strategy

A state whose blocks all have height one is a star forest, each row acting as the centre of a star. For $r>=0$ define
$ L_r (t)=sum_(j>=0) (r-2^j)_+ binom(t,j), quad a_+=max(a,0), $
where $binom(t,j)=0$ whenever $j>t>=0$.

#result[
*Star criterion.* A star forest of at most 29 stars with nonnegative widths is searchable in $t$ tests if and only if every subset of $r$ stars has deficits summing to at least $L_r (t)$.
]

Necessity holds for any number of stars: at $t=0$ at most one pair can remain, and at $t>=1$ restricting to $r$ stars whose centres split into $a$ and $r-a$ places every column piece once across the mixed and pure replies, yielding at least
$ L_r (t-1) + L_a (t-1) + L_(r-a) (t-1) >= L_r (t) $
by minimizing termwise at $a=floor(r/2)$ and applying Pascal's identity.

Sufficiency for at most 29 stars is #link(star+"#page=2")[Karpelevitch, Theorem 1.3]: the sum of the $r$ largest widths is bounded by the prefix sum of Aigner's partition,
$ N_r (t)=sum_(j>=0) min(r,2^j) binom(t,j)=r 2^t-L_r (t). $
Zero-width stars may be dropped before applying the theorem, and longer prefixes follow by monotonicity of $N_r (t)$. Every terminal state in our exact and transfer strategies has at most 25 stars.

#br()
= 3. Weighted bounds for small states

A weighted profile $Z$ lists pairs $(r_i,w_i)$ with heights $r_i>=1$ and weights $w_i in {1,2}$, sorted nonincreasingly. We bound $sum_i w_i d_i$ below across all $t$-test searchable realizations. At $t=0$ at most one block can have positive width (necessarily height 1 and width 1), giving
$ sum_i w_i - max({0} union {w_i : r_i=1}). $
On a star forest we apply §2 once to the full layer ${(r_i,1)}$ and once to the weight-two layer ${(r_i,1):w_i=2}$.

On any other weighted profile, for each ordered row choice $x+y=r$ in a block of weight $w$, choose integers $0<=i,j<=w$ (forcing $i=0,j=w$ when $x=0$ and $i=w,j=0$ when $y=0$) and form three child profiles across replies 2, 0 and 1:

#tbl((auto,auto,auto),[Reply 2],[Reply 0],[Reply 1],
  [$(x,i)$],[$(y,j)$],[$(x,w-j), (y,w-i)$])

Omitting zero weights, the three child weighted sums add identically to $w(u+v)$ in each block. Taking the maximum over valid allocations and then the minimum over row choices yields a valid bound at budget $t$. Next, for every unit-weight profile $Z_1$, integer integrality upgrades its bound to $ceil(B(2 Z_1)/2)$ from the doubled profile $2 Z_1$, after which any mixed-weight profile may also take the sum of the upgraded unit bounds on its two layers.

#result[
*Lemma 1.* For $t>=24$, with $c=binom(t,2)$ and $(r;a)$ denoting height $r$ with $a$ stars:

#tbl((auto,auto,auto,auto),[Profile],[Lower bound],[Profile],[Lower bound],
  [$(4;0)$],[$2t-2$],[$(6;1)$],[$3c-8t+23$],
  [$(5;2)$],[$3c-6t+19$],[$(6;2)$],[$4c-10t+30$],
  [$(5;3)$],[$4c-7t+22+floor((t-2)/2)$],[$(7;0)$],[$3c-11t+37$],
  [$(6;0)$],[$2c-6t+21$],[],[])
]

#raw("weights.py") verifies Lemma 1 over all 434 weighted profiles of row total at most 8 (21,961 ordered cuts and 191,295 sorted allocations) by computing values through $t=29$ and checking the two parity quadratics at $24+p+2x$ ($p in {0,1}$) by forward-difference induction, exactly as in #link(gh+"e451b2090f1e4d2414b0c4b74f1eb3d6e6517d3e/certificates/WeightedFrontiers/Proof.pdf")[_Exact search with 22 and 23 rows_].

#br()
= 4. Simultaneous upper bounds on $(7;1)$

The 24- and 25-row frontiers depend critically on the tight parity-sensitive deficit of one seven-row block and one star, which exceeds the single-step recurrence of §3.

#result[
*Lemma 2.* For every integer $t>=32$, any searchable state of profile $(7;1)$ has deficit sum at least
$ B_(7,1) (t) = 4binom(t,2) - 12t + 41 - floor((t+1)/2). $
]

To prove Lemma 2 for $t=t_0+2x$ ($t_0 in {32,33}$, $x>=0$), suppose for contradiction that a searchable $(7;1)$ state has total deficit at most $B_(7,1)(t_0+2x)-1$. Represent quadratics in $x$ in the binomial basis $1,x,binom(x,2)$. At any node in the history of mixed replies with block heights $h=(r_1,...,r_m)$ and remaining budget $t=s+1$, we maintain a finite set of proved inequalities $sum_i w_i d_i <= U_w (x)$ with $w_i in {1,2}$, initialized at $(7,1)$ by $w=(1,1)$ and $U_(1,1)(x)=B_(7,1)(t_0+2x)-1$.

Fix a first row choice $p=(x_1,...,x_m)$ on $h$. By complementing the test we need only check $p<=h-p$ lexicographically. For each active cap $(w,U_w)$, each multiplier $f in {1,...,floor(2/max(w))}$, and each allocation of $f w$ across replies 2, 0 and 1 as in §3, the proved lower bounds $L_2(x),L_0(x)$ from §3 on the pure replies at budget $s$ imply
$ sum_j v_j d'_j <= U'(x) = f U_w (x) - L_2 (x) - L_0 (x) $
for the mixed reply's blocks of positive height (kept in fixed order, with weights $v_j in {0,1,2}$). Whenever every $v_j$ and both nonconstant coefficients of $U'$ are even, dividing by 2 and replacing the constant term $U'_0$ by $floor(U'_0/2)$ preserves validity at every integer $x>=0$.

Compare $U'$ with the §3 lower bound $L_1(x)$ on the sorted positive-weight mixed profile: if $U'_0 < L_1(0)$ and $U'_j <= L_1(j)$ for $j=0,1,2$, then $U'(x) < L_1(x)$ for all $x>=0$, ruling out row choice $p$. Otherwise retain for each nonzero weight vector $v$ the lexicographically smallest implied vector $U'$ (discarding looser caps only weakens hypotheses) and recurse to budget $s$.

#raw("corner.py") executes this search from $t_0=32$ and $t_0=33$. Every branch terminates in contradiction within four tests, visiting `{0: 8, 1: 18, 2: 30, 3: 48}` symmetry-reduced row choices by depth at $t_0=32$ and `{0: 8, 1: 18, 2: 30}` at $t_0=33$.

#br()
= 5. Period-six forward-difference induction

At eight rows we also use #link(fixed+"#page=2")[Karpelevitch, Theorem 1]: for every $t>=13$, a single eight-row block has deficit at least
$ B_8 (t) = 2t^2 - 16t + 44 - floor((t-13)/3). $
Combining period-two bounds from Lemmas 1 and 2 with the period-three bound $B_8$ yields quasi-polynomials of period $6=lcm(2,3)$ and degree at most 4 through 25 rows.

Represent any degree-$d$ polynomial $f(x)=sum_(i=0)^d a_i binom(x,i)$ by its vector of forward differences $(a_0,...,a_d)$ at $x=0$. The shift operator $E(a_0,...,a_d)=(a_0+a_1,...,a_(d-1)+a_d,a_d)$ represents $f(x+1)$, and $a_i>=b_i$ for all $i$ implies $f(x)>=g(x)$ for every integer $x>=0$.

Fix base $b=198$, period $P=6$ and degree $d=4$. For each profile $h$, let $F_q$ ($0<=q<=5$) be the difference vector sampled from the finite values at budgets $b+q+6x$ for $x=0,...,4$. An induction step across all budgets above $b$ reduces to six vector checks linking child residue $q$ to parent target $G_q$:

#tbl((auto,auto,auto),
  [Child budget],[Child vectors],[Parent target $G_q$],
  [$b+q+6x$ ($0<=q<=4$)],[$F_q$ on each child],[$F_(q+1)$ on parent],
  [$b+5+6x$],[$F_5$ on each child],[$E F_0$ on parent])

Once every profile's base values $F_q (0)$ match the finite table at $b+q$ and every transition at budget $b+q+6x+1$ dominates $G_q$ coefficientwise, mathematical induction on the budget establishes the lower bound $F_q (x)$ at $t=b+q+6x$ for every $q in {0,...,5}$ and every integer $x>=0$.

#br()
= 6. All profiles through 25 rows

For general profiles up to 25 rows we assign one unit of each block's deficits. In the default rule, split blocks ($x y>0$) place both deficits on the mixed reply, while unsplit blocks place the used deficit on the mixed reply and the other on its pure reply, producing sorted height tuples $(A,B,M)$. Three profiles require choosing the best unit allocation across replies for each row cut:
$ S = {(9,1,1), quad (9,1,1,1), quad (18,5,2)}. $
On $h in S$, each block independently places its selected piece on reply 2 or 1 and its unselected piece on reply 0 or 1 (subject to positive height), taking the maximum over all $4^s$ allocations (where $s$ blocks split internally) for each fixed row choice before taking the minimum over row choices. For $h=(4)$ we use $min(2 b_(t-1)(3), b_(t-1)(2,2))$ as in earlier rounds.

At $t=0$ the base value is the number of blocks, minus one if a star is present. For $1<=t<=227$ ($227=198+6 times 5-1$) #raw("lower.py") fills the finite table in order of nondecreasing row sum and nonincreasing length, taking maxima with Lemma 1 from $t>=24$, Lemma 2 on $(7,1)$ from $t>=32$, and $B_8(t)$ on $(8)$ from $t>=13$. Symmetry reduction sorts selected counts within equal-height groups and identifies complements $p$ and $h-p$.

#tbl((auto,auto,auto,auto),
  [Profiles ($<=25$ rows)],[Symmetry-reduced cuts],[Distinct default triples],[Base $b$],
  [9,296],[8,320,382],[4,470,152],[198])

On the nine profiles covered by Lemmas 1–2 and $B_8$, #raw("lower.py") verifies that all six vectors $F_q$ agree with the proved closed forms. On the three profiles in $S$ (having 15, 20 and 171 symmetry-reduced cuts), for each $q in {0,...,5}$ and each cut it exhibits a unit allocation whose child vectors sum to at least $G_q$ coefficientwise. On all remaining 9,284 profiles every default triple $(A,B,M)$ dominates $G_q$ coefficientwise for all $q in {0,...,5}$.

#br()
= 7. Verification of the first test

Let $D^*_H (k)$ denote the target formula of Theorem 1 for $H in {24,25}$, together with the proved 20-row quartic $D^*_20 (k)=4C_4-58C_3+510C_2-3258k+16718$ from #link(gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers/Proof.pdf")[_Five quartic frontiers_]. Suppose the first test on $H$ rows has smaller side $j in {0,...,floor(H/2)}$, leaving mixed profile $m=(H-j,j)$ (or $(H)$ if $j=0$). For the claimed split $j=H-17$ ($j=3,7,8$ for $H=20,24,25$), the lower bound on $m$ at budget $k-1$ matches $D^*_H (k)$ throughout the ranges below, establishing $D_H (k)>=D^*_H (k)$.

For every competing split $j != H-17$, we prove a strict excess over $D^*_H (k)$. Each of the two root column pieces appears opposite the larger side of $H-j$ rows on one of the replies (replies 2 and 1 when $j>0$; replies 0 and 1 when $j=0$). Thus the root deficit is bounded below by $b_(k-1)(m)$, by $2 b_(k-1)(H-j)$, and—once height $r=H-j$ has already been proved at $k-1>=k_0(r)$—by $2 D^*_r (k-1)$. Checking $H=20,24,25$ in increasing order supplies $r=20$ for splits $20+4$ and $20+5$, and $r=24$ for $24+1$. Whenever none of those three direct bounds exceeds $D^*_H (k)$, #raw("lower.py") enumerates every second row choice $p$ on $m$ and finds a unit allocation across the three replies at budget $k-2$ with strict excess.

#tbl((auto,auto,auto,auto),
  [Rows $H$],[First $k$],[Min excess, $k<=199$],[Min excess at $k=200+q+6x$ ($q=0,...,5$)],
  [20],[33],[1,626],[139568, 141066, 142572, 144086, 145608, 147138],
  [24],[50],[2,342],[164800, 166526, 168262, 170006, 171760, 173522],
  [25],[83],[48,100],[390755, 395099, 399469, 403860, 408278, 412718])

For $k<=199$ the comparisons use exact finite entries; for $k=200+q+6x$ the child budgets $k-1$ and $k-2$ lie at $198+p+6x$ or $198+p+6(x+1)$, so $F_p$ or $E F_p$ applies directly with nonnegative higher differences and strictly positive constant margin.

#br()
= 8. Strategies attaining the periodic bounds

Each strategy file in #raw("trees/") stores $[H, D_"root"]$ followed in preorder (replies 2, 0, 1) by pairs $[x, U]$ for each block of a non-star state, stopping at star forests. For stride $s in {2,6}$ and base $k_0$, a budget $k=k_0+s z$ ($z>=0$) evaluates any 5-tuple $U=(u_0,...,u_4)$ as $U(z)=sum_(i=0)^4 u_i binom(z,i)$ and selects $x$ rows and $2^(t-1)-U(z)$ columns at remaining budget $t$.

#tbl((auto,auto,auto),
  [Height],[Budgets],[Root deficit vector in $binom(z,i)$],
  [24],[$97+2z$],[$(13871682, 1423000, 107380, 5296, 128)$],
  [24],[$98+2z$],[$(14570085, 1476036, 110012, 5360, 128)$],
  [25],[$97+6z$],[$(15491171, 5143807, 1192653, 172260, 11664)$],
  [25],[$98+6z$],[$(16272609, 5331115, 1220553, 174204, 11664)$],
  [25],[$99+6z$],[$(17083410, 5522938, 1248777, 176148, 11664)$],
  [25],[$100+6z$],[$(17924303, 5719330, 1277325, 178092, 11664)$],
  [25],[$101+6z$],[$(18796030, 5920345, 1306197, 180036, 11664)$],
  [25],[$102+6z$],[$(19699335, 6126037, 1335393, 181980, 11664)$])

#raw("verify.py") checks that each root vector equals the stride-$s$ forward differences of $D^*_H$ at $k_0$, that every root selects 17 rows, and that all residue classes for a given $H$ use the *exact same sequence of row choices* `p`. Only the column-deficit polynomials shift across residue classes.

== Nonnegative integer widths at every budget

At depth $m$ from base $k_0$, the remaining budget is $a+s z$ with $a=k_0-m>=0$. The checker verifies that every block deficit $D$ has integer entries $0<=d_i<=2^a$, and at each test both $U$ and $V=D-U$ have integer entries in $[0,2^(a-1)]$. Since $s>=2$,
$ 0 <= sum_(i=0)^4 u_i binom(z,i) <= 2^(a-1) sum_(i=0)^4 binom(z,i) <= 2^(a-1+z) <= 2^(a-1+s z), $
and similarly for $V(z)$. Thus both column pieces have nonnegative integer widths summing to the parent width at every budget $k_0+s z$, and the root width $2^k-D_"root"(z)$ is strictly positive because $d_i < 2^(k_0)$ for $i=0,...,4$.

#br()
= 9. Endpoints, transfer, and the 26-row corollary

At every star-forest leaf with remaining budget $a+s z$ and $m<=25$ stars, #raw("verify.py") sorts the $m$ deficit vectors independently in each of the five coordinates $i in {0,...,4}$ and sums the $r$ smallest $i$-th coordinates for each $1<=r<=m$. Because the $r$ smallest coordinates lower-bound the $i$-th coordinate of *every* $r$-star subset sum, verifying that these coordinatewise minima dominate the stride-$s$ difference vector of $L_r (a+s z)$ certifies all $2^m$ subset inequalities simultaneously for every $z>=0$. Since $m<=25<=29$, the Star Criterion of §2 completes all eight exact strategies and proves Theorem 1.

#tbl((auto,auto,auto,auto,auto,auto),
  [Height],[Files],[Tests in tree],[Leaves],[Prefix checks],[Max stars / depth],
  [24],[2 (mod 2)],[1,861],[3,723],[10,748],[24 / 23],
  [25],[6 (mod 6)],[2,096],[4,193],[12,016],[25 / 24])

== Proof of Theorem 2 ($H in {24,25,26}$, $k>=97$)

- *$H=24$ ($24 -> 23$):* Two stride-2 files #raw("transfer-23-97.json") and #raw("transfer-23-98.json") (each with 1,410 tests and 2,821 leaves) construct 23-row strategies at $k=97+2z$ and $98+2z$ whose root deficits $Q_23 (k)$ satisfy
  $ D_24 (97+2z) - Q_23 (97+2z) &= (1107328, 169382, 13005, 652, 16), \
    D_24 (98+2z) - Q_23 (98+2z) &= (1265050, 175804, 13329, 660, 16) $
  in the basis $binom(z,i)$, so $n(k,23) >= 2^k - Q_23 (k) >= n(k,24) + 1$ for all $k>=97$.
- *$H=25$ ($25 -> 24$):* Both exact formulas of Theorem 1 hold for $k>=97$. Across all six residues $k_0 in {97,...,102}$, #raw("verify.py") checks coefficientwise that $D_25 (k_0+6z) - D_24 (k_0+6z)$ has all five forward differences strictly positive (constant terms $1619489$ through $2067166$, top difference $1296$), whence $n(k,24) - n(k,25) = D_25 (k) - D_24 (k) >= 1$.
- *$H=26$ ($26 -> 25$):* Fix $k>=97$ and set $n^* = n(k,25)$. Suppose for contradiction that a $k$-test strategy searches $26 times n^*$, and let its first test select $s in {0,...,26}$ rows. Deleting any single row yields a valid $k$-test strategy on $25 times n^*$, which is optimal for 25 rows; by Theorem 1, the induced first test on the remaining 25 rows must split them $17+8$, i.e., select $8$ or $17$ rows. If $s=0$ or $s=26$, deleting a row leaves $0$ or $25$ selected rows, impossible. If $1<=s<=25$, there exist both a selected row (whose deletion leaves $s-1 in {8,17}$, so $s in {9,18}$) and an unselected row (whose deletion leaves $s in {8,17}$), contradicting ${9,18} inter {8,17} = emptyset$. Hence $26 times n^*$ is unsearchable, so $n(k,26) <= n^* - 1 = n(k,25) - 1$.

#br()
= 10. Continuing the search at a forest

While Theorem 1.3 of #link(star)[arXiv:2609.38284v2] suffices for the existence of star-forest continuations, #raw("search.py") constructs explicit integer queries all the way to a single pair. Given star widths $w_0,...,w_(m-1)$ at budget $s+1$ satisfying $sum_(i in J) w_i <= N_(|J|)(s+1)$, first partition the centres into selected centres $A$ and unselected centres $B$ so that every subset $J$ obeys
$ sum_(i in J) w_i <= N_(|J|) (s) + N_(|J inter A|) (s) + N_(|J inter B|) (s). $
Sorting $w$ nonincreasingly, only prefixes of $A$ and $B$ need be checked, and any prefix violation persists under extension, allowing fast backtracking in #raw("choose_centres").

Once $(A,B)$ is chosen, write $I={0,...,m-1}$ and decompose each of the three concave bounds $S in {I, A, B}$ via second differences $c_d = a'_d - a'_(d+1) >= 0$, where $a'_d = N_d (s) - N_(d-1) (s)$ ($1<=d<=|S|$) and $a'_(|S|+1)=0$, so $N_j (s) = sum_(d=1)^(|S|) c_d min(j,d)$. Introducing a source node of capacity $d c_d$ feeding each $i in S$ with capacity $c_d$, and edges $i -> "sink"$ of capacity $w_i$, max-flow min-cut guarantees an integral flow saturating all $w_i$. The flow through the $S=I$ nodes gives the mixed widths $m_i$; selecting $w_i - m_i$ leaves for $i in A$ and $m_i$ leaves for $i in B$ produces three majorized child forests at budget $s$.

#br()
= 11. Reproducing the results

Run from the certificate directory with Python 3.9 or later (standard library only):

#raw("python3 -B verify.py\npython3 -B search.py 24 97 23 -1\npython3 -B search.py 25 400 12 314159 --trace\npython3 -B simulate.py",block:true)

#raw("verify.py") executes #raw("weights.py"), #raw("corner.py"), #raw("lower.py") and all ten tree reconstructions in order, terminating with `All checks passed.` Below are sample exact evaluations near 400 tests (17 rows selected at the root):

#tbl((auto,auto,auto,auto,auto,auto,auto,auto),
  [Rows],[Tests],[Deficit],[Selected deficit],[Rows],[Tests],[Deficit],[Selected deficit],
  [24],[400],[7,162,085,021],[3,783,394,064],[25],[402],[8,214,884,810],[3,809,219,517],
  [24],[401],[7,237,183,762],[3,833,374,583],[25],[403],[8,300,606,003],[3,738,777,640],
  [25],[400],[8,045,436,328],[3,683,823,042],[25],[404],[8,386,996,449],[3,793,407,805],
  [25],[401],[8,129,829,405],[3,743,749,764],[25],[405],[8,474,059,623],[3,851,077,630])

#raw("simulate.py") verifies the first star-forest step across all $2 times 3,723 + 6 times 4,193 = 32,604$ terminal leaves of the eight exact strategies and runs 1,776 complete oracle searches across boundary columns, random columns, and all-ones mixed paths.

== Sources and scope

The open problems addressed here are from F. Karpelevitch, #link(fixed+"#page=8")[_Quantitative group testing with a fixed shore_, §5.2] (using his eight-row Theorem 1 on #link(fixed+"#page=2")[page 2]) and #link(paper+"#page=9")[_Certified exact bounds for adaptive quantitative group testing with two defectives_, Conjecture 5.1]. Sufficiency on star forests uses #link(star+"#page=2")[_Aigner’s majorization conjecture in quantitative group testing_, Theorem 1.3]. Together with #link(gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers")[_Five quartic frontiers_] and #link(gh+"e451b2090f1e4d2414b0c4b74f1eb3d6e6517d3e/certificates/WeightedFrontiers")[_Exact search with 22 and 23 rows_], exact eventual formulas are now certified for every fixed shore through 25 rows, and large-budget antidiagonal transfer ($k>=100$) is certified through 26 rows. Both problems remain open for general parameters.
