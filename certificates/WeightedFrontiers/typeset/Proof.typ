#import "style.typ": body, result, teal, muted, ink, rule
#let fixed = "https://arxiv.org/pdf/2611.09076v2"
#let paper = "https://arxiv.org/pdf/2609.38489"
#let star = "https://arxiv.org/pdf/2609.38284v2"
#let gh = "https://github.com/Cameron-Lyons/open-math-agents/tree/"
#let tbl(cols,..cells) = align(center,table(columns:cols,align:center+horizon,stroke:none,
  inset:(x:7pt,y:4pt),fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},..cells))
#show: body.with(title:"Exact search with 22 and 23 rows",number:"2611.09076",running:"22 and 23 rows",field:"Quantitative group testing",source:fixed,written:gh+"20f9dd12bf5af44566cfbc7cf039d5706f0c8f68/certificates/SecondTerm")
#set text(size:14.85pt)
#set par(leading:.72em,spacing:.96em)
#show raw: set text(size:10.7pt)
#show math.equation.where(block:true): set block(above:.53em,below:.53em)
#let br = pagebreak

= Exact search with 22 and 23 rows

One item is hidden in each of two disjoint sets of sizes $H$ and $n$. A test selects any subset of their union and reports how many hidden items it contains. Later tests may depend on earlier replies. Let $n(k,H)$ be the largest width $n$ for which $k$ tests always suffice to identify the pair. Write
$ D_H (k)=2^k-n(k,H), quad C_i=binom(k,i). $

#result[
*Theorem 1.* The following formulas give the exact deficits.
$ D_22 (k) &= 6C_4 - 92C_3 +838C_2 -5461k +28332 && quad (k>=112), \
  D_23 (k) &= 7C_4 -109C_3 +1003C_2 -6569k +34144 && quad (k>=106). $
Every optimal first test splits the rows $17+5$ and $17+6$, respectively, up to interchanging the sides of the test. For each height a fixed finite family of initial row choices suffices throughout the stated range.
]

For example, with 400 tests the maximum width is $2^400 - 5,395,170,132$ at 22 rows and $2^400 - 6,278,664,044$ at 23 rows. The former gains 231,962,625 columns over the explicit example in #link(gh+"20f9dd12bf5af44566cfbc7cf039d5706f0c8f68/certificates/SecondTerm/Proof.pdf")[_The second term in fixed-shore search_].

#result[
*Theorem 2.* For $H in {22,23}$ and $k>=100$,
$ n(k,H-1) >= n(k,H) + 1. $
]

These are cases of the questions in #link(fixed+"#page=8")[Karpelevitch, §5.2] and of #link(paper+"#page=9")[his antidiagonal transfer conjecture]. The thresholds here are sufficient. We do not assert that they are sharp.

This is a computer-assisted proof. All comparisons and the reconstruction of the strategies use integers. The proof of sufficiency at star forests uses a majorization theorem. The converse tracks two copies of a small subproblem. Rounding before using its bound in a larger problem preserves a parity correction.

#br()
= 1. States and test replies

A block of positive height $r$ consists of $r$ rows and $ell$ columns. Any pair in it is possible. A state is a list of blocks with pairwise disjoint row sets and pairwise disjoint column sets. The possible pairs are the union of their rectangles. We keep empty rectangles of width zero when convenient.

At budget $t$ every searchable block has $ell<=2^t$. Indeed, fix a row and each test has at most two possible replies. Call $2^t-ell$ the block's deficit. A strategy remains valid upon deleting possibilities. In particular we may keep only some blocks or restrict a block to fewer rows or columns.

Let $s=t-1$. In a test write $x,y$ for the selected and other row counts in a block and $2^s-u,2^s-v$ for the two column counts in the same order. The possible pairs after each reply are again disjoint blocks. Write each as (height, deficit), omitting zero heights.

#tbl((auto,auto,auto),
  [Reply],[Blocks],[Column pieces used],
  [2],[$(x,u)$],[Selected],
  [0],[$(y,v)$],[Other],
  [1],[$(x,v), (y,u)$],[Both when $x y > 0$])

We call 1 the mixed reply, 0 and 2 the pure replies. Each column piece occurs on at least one reply at positive height. Applying the binary bound there shows $u,v>=0$. The parent deficit is $u+v$. The calculation also works at a test after which no possibilities remain on a particular branch. A strategy that stops early can be padded by arbitrary tests.

== Why a shared piece matters

If $x y>0$, the same $u$ occurs opposite $x$ rows in a pure state and $y$ rows in the mixed state. Adding both deficits directly would count $u$ twice. We will instead assign integer weights to occurrences. This lets both replies constrain the same piece, with an exact accounting of how many copies we used.

#br()
= 2. The endpoint of a strategy

A state of height-one blocks is a star forest. The row of a block is the centre of its star. For $r>=0$ put
$ L_r (t)=sum_(j>=0) (r-2^j)_+ binom(t,j), quad a_+=max(a,0). $
Here and below binomial coefficients vanish if the lower argument exceeds the nonnegative upper one.

#result[
*Star criterion.* For at most 29 stars with nonnegative widths, the state is searchable in $t$ tests precisely when the deficits of every subset of $r$ stars sum to at least $L_r (t)$.
]

Necessity holds without the support bound. At zero tests at most one pair is possible. At a positive budget restrict to the $r$ stars and partition their centres into groups of sizes $a$ and $r-a$. All column pieces occur exactly once among the mixed and pure replies, including zero-width pieces. Induction gives a cost at least
$ L_r (t-1) + L_a (t-1) + L_(r-a) (t-1). $
The last two terms are minimized by a balanced partition, term by term in the defining sum. For each $j$ the two positive parts then add to $(r-2^(j+1))_+$. Pascal's identity gives the claim.

Sufficiency is #link(star+"#page=2")[Karpelevitch, Theorem 1.3]. In the weak majorization convention the sum of the $r$ largest widths is bounded by the first $r$ entries of Aigner's partition. This prefix bound is
$ N_r (t)=sum_(j>=0) min(r,2^j) binom(t,j)=r 2^t-L_r (t). $
In particular the subset formulation above agrees with the theorem. Stars of width zero can first be dropped. Prefixes beyond the support then follow from monotonicity of $N_r (t)$.

Our largest endpoint has 23 stars. No claim about an arbitrary number of stars is needed.

#br()
= 3. Two weights for the small states

A weighted profile $Z$ records just the heights and weights $(r_i,w_i)$, with $w_i in {1,2}$. Here $w_i$ denotes a weight, and we write $d_i$ for the deficit of the corresponding block. We seek a lower bound on $sum_i w_i d_i$ valid for *every* searchable realization. At zero tests we can take
$ sum_i w_i - max({0} union {w_i : r_i=1}). $
In a star forest use §2 once on all stars and once on the sublist of weight two. This also gives zero for the empty list.

== One step of the lower bound

For each row choice $x+y=r$ of a block with weight $w$, assign $i$ units of $u$ to reply 2 and $j$ units of $v$ to reply 0. The mixed reply gets the remaining weights. Use the following three lists of (height, weight).

#tbl((auto,auto,auto),[2],[0],[1],
  [$(x,i)$],[$(y,j)$],[$(x,w-j), (y,w-i)$])

Take $0<=i,j<=w$ integral. Require $i=0,j=w$ if $x=0$ and $i=w,j=0$ if $y=0$. Drop zero weights. Do this independently in every block. The sum of weighted costs on the three restricted states is exactly the parent's weighted cost.

For a fixed row choice each allocation therefore gives a valid lower bound by adding three child bounds at budget $t-1$. Take the maximum over allocations, then the minimum over row choices. This order allows the proof to choose how to count pieces after seeing which rows were tested.

For example, with $x y>0$, $w=2$ and $(i,j)=(1,0)$, one copy of $u$ is available on each of the mixed and selected pure states, while both copies of $v$ are used on the mixed state.

#br()
= 4. Seven auxiliary inequalities

After the preceding step, the weight-one bound on any list can be increased to at least half the uniform weight-two bound rounded up. The cost is an integer. Next, on any weighted profile we can also use the improved unit bounds on its two layers, namely every block and just the doubly weighted blocks. Add them and take the better bound. This order requires no simultaneous assumptions at the new budget.

#result[
*Lemma.* For $t>=24$, with $c=binom(t,2)$, the sum of deficits is bounded below as follows. The notation $(r; a)$ means one block of height $r$ and $a$ stars.

#tbl((auto,auto),[Profile],[Lower bound],
  [$(4;0)$],[$2t-2$],
  [$(5;2)$],[$3c-6t+19$],
  [$(5;3)$],[$4c-7t+22+floor((t-2)/2)$],
  [$(6;0)$],[$2c-6t+21$],
  [$(6;1)$],[$3c-8t+23$],
  [$(6;2)$],[$4c-10t+30$],
  [$(7;0)$],[$3c-11t+37$])
]

== Integer certificate for the lemma

#raw("weights.py") enumerates every partition of each row total through eight and all assignments of weights up to two, identifying permutations of the same profile. It has 434 profiles including the empty one. It makes all 21,961 ordered row choices on non-star profiles. There are 191,295 allocations after identifying equal triples at the same cut.

It computes the bounds above through budget 29. To prove the infinite tails it uses two quadratics per profile. For $p=0,1$ the three samples at $24+p+2x$, $x=0,1,2$, specify a candidate in the basis $1,x,binom(x,2)$. The induction on the next page certifies each candidate independently of how the samples were chosen.

#br()
= 5. How the infinite checks work

Represent $f(x)$ by $(a_0,...,a_d)$ when
$ f(x)=sum_(i=0)^d a_i binom(x,i). $
The coefficients are its successive forward differences at zero. Replacing $x$ by $x+1$ adds the next coefficient to each entry, taking $a_(d+1)=0$. Call this operation $E$. Coefficientwise dominance proves the corresponding inequality at every integer $x>=0$.

Let $F_0,F_1$ be the two vectors for a profile at budgets $b+2x,b+1+2x$. To prove every step of induction, perform both comparisons.

#tbl((auto,auto,auto),
  [Child budget],[Child vectors],[Parent target],
  [$b+2x$],[$F_0$ for each child],[$F_1$ for parent],
  [$b+1+2x$],[$F_1$ for each child],[$E F_0$ for parent])

== Proof of the lemma, continued

Here $b=24$ and $d=2$. The constant terms agree with the finite values at both bases. On star forests the two-layer expression is quadratic since $r<=8$. The checker verifies its three coefficients.

First consider a unit profile and write $G$ for the parent target. For every row choice it suffices to find an allocation with child sum dominating $G$. Alternatively the checker uses the uniformly doubled profile. In this case for every row choice the sum must dominate
$ 2G-(1,0,0). $
This suffices because the unit cost and $G(x)$ are integers. Only bounds at the preceding budget are used in these tests.

Now every other target either follows from the two unit layers just proved or passes the direct allocation check at its own weights. Finally the checker compares both coefficient vectors for each of the seven unit profiles with the formulas in §4. This proves the lemma.

#br()
= 6. All profiles through 23 rows

At larger row totals we use only one copy of each deficit. On the mixed reply count both pieces of every internally split block. When $x y=0$ count the piece on the mixed reply and the other on its pure reply. Denote the three lists of heights so obtained by $A,B,M$. Their costs add to the parent cost.

Write $b_t (h)$ for the computed bound at profile $h$. At zero the value is the number of blocks minus one if a star occurs, and the number of blocks otherwise. Use
$ b_t (h) = min_"row cuts" ( b_(t-1) (A)+ b_(t-1) (B)+ b_(t-1) (M) ). $
For a single four-row block take instead the smaller of twice the three-row bound and the bound for $(2,2)$, both at $t-1$. Indeed if at least three rows lie on one side then each column piece occurs opposite those rows on some reply. Otherwise the mixed reply has two pairs of rows. From budget 24 onward take the maximum with the lemma wherever it applies.

== Exhaustiveness of the computation

The lists are partitions of totals from 0 through 23. Within a group of equal heights we may sort the selected counts. Complementing the entire test exchanges pure replies. To compare complements, reverse the counts inside each equal-height group after complementing. Keep the lexicographically smaller representative, including ties.

This sorting uses the symmetry of the *bound*. The columns and their deficits can be different across equal heights. The argument relabels entire blocks and applies inequalities valid for arbitrary widths.

A strict split increases the length of the mixed list. Otherwise that list stays the same. The pure lists have no larger total and equality requires the original list. Thus we can fill the finite table in order of increasing total and decreasing length at equal total. Every reference to the list itself uses the previous budget.

#br()
= 7. Verification of the first test

#raw("lower.py") obtains the large table through budget 159. It uses §5 with $b=150$ and $d=4$, taking five sample values for each parity. At the seven profiles it checks agreement with §4. Elsewhere it checks coefficientwise that *every* cut gives at least the proposed vector in both comparisons. This proves lower bounds at all budgets, even for strategies that may repeatedly leave every row block intact.

#tbl((auto,auto,auto),
  [Profiles],[Row choices after symmetry],[Distinct triples, summed],
  [5,763],[3,134,656],[1,823,763])

Let $P_H (k)$ denote the polynomial in Theorem 1 and $j$ the smaller side of a first row split. On the mixed reply the profile is $m=(H-j,j)$ with any zero omitted. Its sum of deficits is the root deficit. For $j=H-17$ its bound is at least $P_H (k)$ in the ranges below.

For any other $j$ we require a strict improvement. We can use the bound on $m$ or twice that on $(H-j)$, since both pieces occur opposite the larger side. If neither comparison suffices, enumerate the next row choice on $m$. For each such choice try all ways to assign the one copy of each column deficit to a reply where it occurs, as in §3. For every choice at least one assignment gives the required strict inequality.

#tbl((auto,auto,auto,auto,auto),
  [Rows],[First $k$],[Through 151],[Even from 152],[Odd from 153],
  [22],[37],[123],[108777],[110329],
  [23],[58],[625],[99046],[100458])

The last three columns give verified lower bounds for the excess over $P_H (k)$ at all other openings. The finite tests use integers. At $k=152+2x,153+2x$ the child budgets are at depths one or two, so the vectors of §5 suffice after at most one shift $E$. A positive constant margin and nonnegative higher coefficients certify strictness.

For instance, after $18+4$, suppose the 18 divides $17+1$ and the 4 stays intact. Retain $17+4$ on mixed and count the other 17-row piece on its pure reply. Also count the old four-row piece on a pure reply. Restriction applies even if both pure pieces share a reply.

#br()
= 8. Strategies attaining the bounds

Each file in #raw("trees/") gives the root height and deficit vector, followed by instructions for tests in preorder. Use one entry per current block. The entry $(x,U)$ selects $x$ rows and $2^(t-1)-U(z)$ columns at budget $t$. Here $z$ is the nonnegative integer parameter fixed at the root. The vectors use $binom(z,i)$, $0<=i<=4$.

#tbl((auto,auto,auto),
  [Height],[Budget],[Root vector],
  [22],[$112+2z$],[$(20921988,1795916,113646,4712,96)$],
  [22],[$113+2z$],[$(21806031,1852156,115990,4760,96)$],
  [23],[$106+z$],[$(18665075,843604,28404,633,7)$])

The checker compares each vector to the forward differences of $P_H$ at the indicated stride. Each root selects 17 rows. At every step the other column piece has deficit vector $V=D-U$ for parent vector $D$. The children use exactly the table of §1. Visit replies 2, 0 and 1 in that order. Keep the parent block order, placing selected rows first within each mixed pair. Stop reading instructions at a star forest.

== Feasible capacities at all budgets

At a block whose remaining budget is $a+s z$, $s in {1,2}$, each coefficient of its deficit must be an integer in $[0,2^a]$. Hence the deficit is between zero and
$ 2^a sum_(i=0)^4 binom(z,i) <= 2^(a+z) <= 2^(a+s z). $
The checker applies this also to each new column piece with base reduced by one. Thus both widths are nonnegative integers summing to the parent width. Strict inequalities on the root coefficients give positive width. Every nonterminal cut splits at least one block, and the reconstruction checks all row counts and depths.

For example, at 112 tests and 22 rows, take 17 rows and $2^111-6,065,991$ columns. The other piece has deficit $20,921,988-6,065,991=14,855,997$. A mixed answer then leaves these 17 rows with the other columns and five rows with the selected columns.

#br()
= 9. Endpoints and transfer

At a leaf, for each coefficient separately, sort the deficits by that coefficient. The sum of the $r$ cheapest entries lower bounds that coefficient in the sum over *any* $r$ stars. The checker compares these sums with the corresponding coefficients of $L_r (a+s z)$. This is a polynomial of degree at most four since there are at most 23 stars.

The minimizing subset may differ between coefficients. Every fixed subset still satisfies all five inequalities and hence the required bound for every $z>=0$. Section 2 completes the strategy. The checker consumes the whole file and verifies the following counts.

#tbl((auto,auto,auto,auto,auto),
  [Base],[Tests in tree],[Leaves],[Prefix checks],[Max depth],
  [112],[1251],[2503],[7677],[21],
  [113],[1251],[2503],[7677],[21],
  [106],[1410],[2821],[8536],[22])

The constructions meet the bounds of §7, proving Theorem 1. At 22 rows the two files have the same row choices. The separate column assignments allow for parity in intermediate inequalities.

== Proof of Theorem 2

For $k=100+z$, the two remaining files give searchable widths $2^k-Q_(H-1) (k)$ on $H-1$ rows by the same tests as above. The difference $P_H (k)-Q_(H-1) (k)$ has the following coefficients in the basis $binom(z,i)$.

#tbl((auto,auto,auto),
  [Transfer],[Tests in tree],[Difference vector],
  [$22 -> 21$],[1205],[$(191035,93014,3416,83,1)$],
  [$23 -> 22$],[1251],[$(888176,92932,3415,83,1)$])

Both differences are at least one. The lower bounds on $D_H$ proved in §7 already apply throughout this range. Thus any searchable $H times n$ allows a searchable $(H-1) times (n+1)$ by restriction. This proves Theorem 2.

#br()
= 10. Continuing the search at a forest

The star criterion suffices for the proof. The simulator also finds actual tests there. Here is why its search terminates. At remaining budget $s+1$ with star widths $a_i$, try each partition $A,B$ of the centres, selecting the centres in $A$. Each width is to be divided between the mixed reply and the pure reply of its group.

For every subset $J$ of the stars require
$ sum_(i in J) a_i <= N_(|J|) (s)+N_(|J ∩ A|) (s)+N_(|J ∩ B|) (s). $
This is necessary by §2 applied to the three replies. Some partition passes, since a successful first test exists. For fixed sizes on the two sides one need only test the largest widths in each group. Process stars from largest to smallest. Every prefix failure persists under every extension, allowing backtracking.

== From subset checks to an integer cut

Make three sets of indices, the entire list, $A$ and $B$. For each such set $S$ of size $m$ let $a'_d=N_d (s)-N_(d-1) (s)$ for $1<=d<=m$ and $a'_(m+1)=0$. The values $c_d=a'_d-a'_(d+1)$ are nonnegative by the prefix formula. Telescoping gives
$ N_j (s)=sum_(d=1)^m c_d min(j,d) quad (0<=j<=m). $

Create one flow node per $(S,d)$, with incoming capacity $d c_d$ from the source and capacity $c_d$ to each star in $S$. Each star goes to the sink with capacity $a_i$. If the stars on the sink side of a cut are $J$, the least cost from a node and its incident source and star edges is $c_d min(d,|J ∩ S|)$. The remaining cut cost is $sum_(i ∉ J) a_i$. Thus the displayed subset conditions give a flow saturating every star by max-flow min-cut.

Integral capacities give integral flow. Each set supplies widths obeying its own prefix bounds by the same capacity calculation. These are three valid forests for the next step. Select the pure leaves of $A$ and the mixed leaves of $B$.

#br()
= 11. Reproducing the results

Run from the certificate directory with Python 3.9 or later. Only the standard library is required.

#raw("python3 -B verify.py\npython3 -B search.py 22 112 21 -1\npython3 -B search.py 23 400 12 314159 --trace\npython3 -B simulate.py",block:true)

#raw("verify.py") proves the auxiliary inequalities, checks the finite and infinite lower bounds and reconstructs all five strategy files. It stops with an error on failure, including in optimized Python. No external solver output is trusted.

#raw("search.py") takes the row count, budget and two hidden indices, starting at zero. A negative column counts from the right. The search receives only answers from the simulated oracle. With #raw("--trace") it prints each test as two lists of half-open intervals. For example, the first command that runs a search uses 112 replies and recovers the last row and last column.

#tbl((auto,auto,auto,auto),
  [Rows],[Tests],[Width deficit],[Selected deficit],
  [22],[400],[5395170132],[2159538927],
  [22],[401],[5451679071],[2196581418],
  [23],[400],[6278664044],[1800094351])

The selected count is $2^(k-1)$ minus the last entry, with 17 selected rows. #raw("simulate.py") exercises the first star continuation at all 7,827 leaves of the three exact files at their starting budgets. It also runs 536 complete searches. These are implementation tests.

== Sources and scope

The open questions are in F. Karpelevitch, #link(fixed+"#page=8")[_Quantitative group testing with a fixed shore_, §5.2] and #link(paper+"#page=9")[_Certified exact bounds for adaptive quantitative group testing with two defectives_, §5]. The star theorem is from #link(star+"#page=2")[_Aigner’s majorization conjecture in quantitative group testing_, Theorem 1.3]. The certificates extend the #link(gh+"f2c39430a02d951cf56dec98be9c7404f7cfc7da/certificates/QuarticFrontiers")[17–21 row method]. The general eventual formula and unrestricted transfer question remain open here.

