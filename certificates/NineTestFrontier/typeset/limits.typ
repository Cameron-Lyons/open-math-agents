#import "style.typ": body, result, teal, muted, ink, rule
#let paper = "https://arxiv.org/pdf/2609.38489"
#let sec = paper+"#page=5"
#let tablec = paper+"#page=15"
#let fig = paper+"#page=17"
#let desk = "https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2733813"
#let prior = "https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2431520"
#let cell(it) = text(weight:"bold",fill:teal,it)
#let tbl(columns,..items) = {
  set text(size:12pt)
  set par(justify:false)
  table(columns:columns,align:center+horizon,inset:(x:6pt,y:5pt),
    fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
    stroke:none, ..items)
}
#let note(it) = text(size:11.2pt,fill:muted,it)
#let K(a,b) = $K_(#a,#b)$
#let label(it) = text(size:11.7pt,fill:teal,weight:"bold",it)
#show: body.with(title:"How many pairs can nine tests identify?",number:"2609.38489",running:"Nine tests",field:"Quantitative group testing",source:sec,written:desk)
#set text(size:13.4pt)
#set par(leading:.70em,spacing:1em)
#show raw: set text(size:10.5pt)
#show math.equation.where(block:true): set block(above:.55em,below:.55em)

= How many pairs can nine tests identify?

Each of two disjoint sets contains one defective item. A test reports how many of the two are in a chosen subset of their union. The choice may depend on all the previous answers. If one set has $m$ items, how large can the other be if we must always identify both defectives in nine tests?

#result[
*Theorem 1.* For side sizes $a>=b>=1$, nine tests suffice exactly when $b<=94$ and $a<=w_b$. The table gives $w_b=n(9,b)$ in the notation of #link(sec)[Karpelevitch, §3.3].
#align(center)[#block(width:100%)[
 #set text(size:11.5pt)
 #table(columns:(1.6fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,),align:center+horizon,stroke:none,inset:(x:1pt,y:1.95pt),
 fill:(x,y)=>if calc.even(y) {rgb("#d6e9e7")} else {white},
 cell[$b$],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],
cell[$w_b$],[512],[511],[503],[496],[481],[473],[457],[447],[432],[419],[406],[394],
cell[$b$],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],
cell[$w_b$],[384],[372],[361],[351],[342],[332],[325],[317],[308],[300],[293],[285],
cell[$b$],[25],[26],[27],[28],[29],[30],[31],[32],[33],[34],[35],[36],
cell[$w_b$],[279],[272],[265],[260],[254],[248],[243],[238],[233],[228],[223],[219],
cell[$b$],[37],[38],[39],[40],[41],[42],[43],[44],[45],[46],[47],[48],
cell[$w_b$],[214],[210],[206],[203],[199],[195],[192],[188],[185],[182],[179],[176],
cell[$b$],[49],[50],[51],[52],[53],[54],[55],[56],[57],[58],[59],[60],
cell[$w_b$],[173],[170],[167],[165],[162],[160],[157],[155],[152],[150],[148],[145],
cell[$b$],[61],[62],[63],[64],[65],[66],[67],[68],[69],[70],[71],[72],
cell[$w_b$],[143],[141],[139],[138],[136],[134],[132],[130],[129],[127],[125],[124],
cell[$b$],[73],[74],[75],[76],[77],[78],[79],[80],[81],[82],[83],[84],
cell[$w_b$],[122],[121],[119],[118],[116],[115],[113],[112],[111],[109],[108],[107],
cell[$b$],[85],[86],[87],[88],[89],[90],[91],[92],[93],[94],[],[],
cell[$w_b$],[105],[104],[103],[102],[101],[100],[99],[98],[96],[95],[],[],
 )]]
]

There are at most *9,016* possible pairs, attained only by $98 times 92$ up to exchange. Every boundary point has an explicit strategy.

== What a test can do

Draw one row for each possible defective on the first side and one column for each possible defective on the second. A square of the resulting rectangle represents a possible pair. If we select $i$ rows and $j$ columns, the four blocks have the following answers.

#align(center)[#block(width:92%)[
  #set par(justify:false)
  #table(columns:(1.3fr,1fr,1.5fr),rows:(auto,36pt,46pt),align:center+horizon,
  inset:5pt,stroke:white+1.8pt,
  fill:(x,y)=>if y*x==0 {rgb("#f0f4f7")} else if x==y {if x==1 {rgb("#b9dfdb")} else {rgb("#d5dfea")}} else {rgb("#fbebcf")},
  [],label([$j$ tested]),label([$b-j$ untested]),
  label([$i$ tested]),[$2$],[$1$],
  label([$a-i$ untested]),[$1$],[$0$])
]]
#align(center)[#note[After answer 1 the two remaining rectangles have disjoint rows and columns.]]

We give explicit strategies for the lower bounds and an exhaustive calculation for the upper bounds. The #link(desk)[public submissions] include a short integer verifier and compact certificates.

#pagebreak()

= The attainable side of the boundary

The first query in #link(fig)[Karpelevitch’s Figure 2] for #K(112,80) selects 47 of the 112 items and 33 of the 80. Its outcomes are
#align(center)[#tbl((1fr,3.5fr,1.5fr),
 cell[Answer],cell[Possible pairs],cell[Count],
 [0],[$65 times 47$],[3,055],
 [1],[$47 times 47$ and $65 times 33$],[4,354],
 [2],[$47 times 33$],[1,551],
)]
The pure outcomes are within the eight-test range in #link(tablec)[Table C.1]. The mixed outcome admits a test selecting $(33,32)$ items in the respective sides of the first rectangle and $(20,10)$ in the second. This leaves
#align(center)[#tbl((.8fr,4fr,1.2fr),
 cell[Answer],cell[Disjoint rectangles],cell[Count],
 [0],[$15 times 14,45 times 23$],[1,245],
 [1],[$33 times 15,32 times 14,23 times 20,45 times 10$],[1,853],
 [2],[$33 times 32, 20 times 10$],[1,256],
)]

== Filling the unused histories

A component of area one contains a known pair. Neither vertex appears in any other component. Suppose the other components admit a strategy with $k$ tests remaining and the number of pairs, including the singletons, is at most $3^k$. Pad the strategy with empty tests to give each leaf depth $k$. Assign the singletons distinct unused words of length $k$ over the alphabet $0,1,2$. The volume bound leaves enough unused words for all of them.

At each node reached by a singleton, include zero, one or both of its endpoints according to the next digit. These choices affect no other pairs. Thus after a volume check one can delete all singleton components and later restore them. This is #link(paper+"#page=3")[Karpelevitch’s Lemma 2.2].

For a direct check on #K(112,80) we used the first four levels of Figure 2, allowing restrictions to smaller rectangles. A fresh search supplied the rest of the strategy. It distinguishes every labeled pair, as checked in the replay tables.


== The upper end of the table

We checked Karpelevitch’s reported $n(9,93)=96$ and $n(9,94)=95$. At $97 times 93$, $96 times 94$ and $95 times 95$ there are 276, 277 and 146 distinct mixed states after the first test. At six tests 142, 24 and 1 lists remain. All fail. The transposed $95 times 94$ strategy therefore gives $n(9,95)=94$. The smaller side cannot exceed 94.

#pagebreak()

= Reaching 98 on a side of 92

The first test on #K(98,92) selects 42 and 37 items from the two sides. Answer 2 leaves #K(42,37) and answer 0 leaves #K(56,55). Both have eight-test strategies. Answer 1 leaves two disjoint rectangles, $56 times 37$ and $55 times 42$. Here are the next two tests along the path of repeated answers of 1. A selection gives counts on the two sides in the order displayed.

#align(center)[#tbl((.8fr,1.6fr,1.45fr,2.6fr),
 cell[Tests left],cell[Rectangle],cell[Selection],cell[If the answer is 1],
 [8],[$56 times 37$],[$40, 26$],[$40 times 11, 26 times 16$],
 [8],[$55 times 42$],[$18, 14$],[$28 times 18, 37 times 14$],
 [7],[$40 times 11$],[$31, 9$],[$31 times 2, 9 times 9$],
 [7],[$37 times 14$],[$18, 7$],[$18 times 7, 19 times 7$],
 [7],[$28 times 18$],[$16, 11$],[$16 times 7,12 times 11$],
 [7],[$26 times 16$],[$2, 1$],[$15 times 2, 24 times 1$],
)]
Each group of rows with the same budget describes a *single* test. All the indicated subsets can be chosen at once because the components use separate labels. In particular, after three mixed answers the number of candidate pairs is
$ 62 + 81 + 126 + 133 + 112 + 132 + 30 + 24 = 700. $
Only $3^6-700=29$ of the remaining answer words can be spared.

== The next test

#align(center)[#tbl((1.3fr,1fr,1.3fr,1fr),
 cell[Rectangle],cell[Select],cell[Rectangle],cell[Select],
 [$31 times 2$],[$15,1$],[$9 times 9$],[$0,0$],
 [$18 times 7$],[$15,7$],[$19 times 7$],[$7,2$],
 [$16 times 7$],[$11,5$],[$12 times 11$],[$6,5$],
 [$15 times 2$],[$8,1$],[$24 times 1$],[$4,0$],
)]
This choice leaves $230, 243, 227$ candidates for answers $0,1,2$ respectively. Each count is at most $3^5=243$. That test of size alone is insufficient. The attached strategies resolve all three states in five tests and also resolve every branch left aside on the path to this example.

#pagebreak()

= Replaying the strategies on labels

For compactness, the strategy files store one instruction for each distinct list of rectangle dimensions and remaining budget. A line begins with the budget, followed by one quadruple $(a,b,i,j)$ per nonunit rectangle. For example, the second test on the previous page is
#align(center)[#raw("8   55 42 18 14   56 37 40 26")]
The two groups may be exchanged. The checker orders the rectangles by their dimensions, transposing each to put its larger side first. It selects the first $i$ and $j$ labels on the respective sides, then sends each isolated pair to a child with available capacity. The components have disjoint sets of labels.

#result[
*Independent replay.* For each input pair, #raw("replay.py") starts at the root and counts actual memberships of those two labels in the prescribed subset. It requires distinct terminal histories for all pairs. The table counts the leaf depths. Column 9, for example, counts pairs that needed all nine tests.
]
#align(center)[#block(width:100%)[
 #set text(size:11.05pt)
 #set par(justify:false)
 #table(columns:(1.5fr,1fr,.65fr,.65fr,.65fr,.82fr,1fr,1.1fr,1.1fr), align:center+horizon,
   inset:(x:1.5pt,y:2.1pt), stroke:none,
   fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
   cell[Sizes],cell[Cuts],cell[4],cell[5],cell[6],cell[7],cell[8],cell[9],cell[Total],
   [$95 times 94$],[443],[0],[5],[10],[16],[341],[8,558],[8,930],
   [$96 times 93$],[421],[0],[6],[8],[10],[306],[8,598],[8,928],
   [$98 times 92$],[420],[0],[5],[8],[12],[318],[8,673],[9,016],
   [$99 times 91$],[406],[0],[4],[8],[14],[354],[8,629],[9,009],
   [$100 times 90$],[420],[0],[4],[8],[15],[347],[8,626],[9,000],
   [$101 times 89$],[418],[0],[5],[7],[14],[310],[8,653],[8,989],
   [$102 times 88$],[414],[0],[4],[8],[13],[315],[8,636],[8,976],
   [$103 times 87$],[425],[0],[7],[6],[12],[322],[8,614],[8,961],
   [$104 times 86$],[426],[0],[7],[6],[11],[335],[8,585],[8,944],
   [$105 times 85$],[445],[0],[6],[8],[11],[334],[8,566],[8,925],
   [$107 times 84$],[438],[0],[5],[7],[12],[349],[8,615],[8,988],
   [$108 times 83$],[431],[0],[5],[7],[18],[331],[8,603],[8,964],
   [$109 times 82$],[429],[0],[5],[9],[9],[380],[8,535],[8,938],
   [$111 times 81$],[454],[0],[5],[7],[15],[346],[8,618],[8,991],
   [$110 times 81$],[423],[0],[5],[9],[9],[380],[8,507],[8,910],
   [$112 times 80$],[418],[0],[1],[13],[27],[393],[8,526],[8,960],
   [$113 times 79$],[431],[0],[4],[10],[12],[410],[8,491],[8,927],
   [$115 times 78$],[421],[0],[2],[6],[15],[360],[8,587],[8,970],
 )]]
“Cuts” counts distinct instructions, including any that select an empty set. The replay uses neither the exclusion program nor the earlier table of optimal values. It gives a separate finite proof of attainability for every row.

#pagebreak()

= Strategies for 60 to 77 items on one side

Read each row from left to right. The first column gives the two sizes. The next counts distinct instructions in the file, and columns 4 through 9 count the pairs identified at each depth. The last column must equal the product of the dimensions.
#align(center)[#block(width:100%)[
 #set text(size:11.6pt)
 #set par(justify:false)
 #table(columns:(1.5fr,1fr,.65fr,.65fr,.65fr,.82fr,1fr,1.1fr,1.1fr), align:center+horizon,
   inset:(x:1.5pt,y:3.05pt), stroke:none,
   fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
   cell[Sizes],cell[Cuts],cell[4],cell[5],cell[6],cell[7],cell[8],cell[9],cell[Total],
   [$116 times 77$],[433],[1],[3],[4],[13],[359],[8,552],[8,932],
   [$118 times 76$],[418],[1],[2],[6],[10],[382],[8,567],[8,968],
   [$119 times 75$],[453],[1],[2],[7],[11],[371],[8,533],[8,925],
   [$121 times 74$],[448],[1],[1],[10],[10],[380],[8,552],[8,954],
   [$122 times 73$],[449],[1],[3],[12],[14],[363],[8,513],[8,906],
   [$124 times 72$],[470],[1],[5],[14],[11],[348],[8,549],[8,928],
   [$125 times 71$],[449],[0],[2],[15],[12],[331],[8,515],[8,875],
   [$127 times 70$],[464],[0],[2],[13],[9],[322],[8,544],[8,890],
   [$129 times 69$],[457],[0],[2],[15],[13],[342],[8,529],[8,901],
   [$130 times 68$],[416],[0],[3],[16],[11],[370],[8,440],[8,840],
   [$132 times 67$],[425],[0],[3],[10],[11],[362],[8,458],[8,844],
   [$134 times 66$],[485],[0],[1],[15],[19],[324],[8,485],[8,844],
   [$136 times 65$],[480],[0],[1],[16],[23],[375],[8,425],[8,840],
   [$138 times 64$],[472],[0],[2],[15],[17],[361],[8,437],[8,832],
   [$139 times 63$],[460],[0],[2],[20],[19],[354],[8,362],[8,757],
   [$141 times 62$],[462],[0],[0],[10],[26],[359],[8,347],[8,742],
   [$143 times 61$],[459],[0],[1],[13],[24],[357],[8,328],[8,723],
   [$145 times 60$],[464],[0],[1],[13],[28],[343],[8,315],[8,700],
 )]]

== An additional check

Each answer history is a word in $0,1,2$. For a terminal history of length $d$ there are $3^(9-d)$ words of length nine with this prefix. Histories of distinct leaves have no common continuation. Thus the sum over leaves of $3^(9-d)$ must be at most $3^9$. We check this independently, as well as the number of distinct leaves and each pair’s answers.

#pagebreak()

= Strategies for 42 to 59 items on one side

The two hidden items stay fixed throughout a replay. At every node the tested subset is determined by the answer history alone. One instruction can therefore serve many different sets of labels.
#align(center)[#block(width:100%)[
 #set text(size:11.6pt)
 #set par(justify:false)
 #table(columns:(1.5fr,1fr,.65fr,.65fr,.65fr,.82fr,1fr,1.1fr,1.1fr), align:center+horizon,
   inset:(x:1.5pt,y:3.05pt), stroke:none,
   fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
   cell[Sizes],cell[Cuts],cell[4],cell[5],cell[6],cell[7],cell[8],cell[9],cell[Total],
   [$148 times 59$],[450],[0],[1],[16],[35],[343],[8,337],[8,732],
   [$150 times 58$],[429],[0],[1],[16],[31],[344],[8,308],[8,700],
   [$152 times 57$],[470],[0],[0],[14],[31],[369],[8,250],[8,664],
   [$155 times 56$],[476],[0],[0],[12],[33],[359],[8,276],[8,680],
   [$157 times 55$],[445],[0],[0],[11],[37],[358],[8,229],[8,635],
   [$160 times 54$],[440],[0],[0],[13],[37],[353],[8,237],[8,640],
   [$162 times 53$],[462],[0],[2],[9],[44],[374],[8,157],[8,586],
   [$165 times 52$],[457],[0],[0],[20],[44],[351],[8,165],[8,580],
   [$167 times 51$],[456],[0],[2],[14],[36],[329],[8,136],[8,517],
   [$170 times 50$],[423],[0],[2],[11],[39],[337],[8,111],[8,500],
   [$173 times 49$],[418],[0],[0],[13],[39],[319],[8,106],[8,477],
   [$176 times 48$],[458],[1],[3],[8],[40],[367],[8,029],[8,448],
   [$179 times 47$],[435],[2],[3],[6],[42],[358],[8,002],[8,413],
   [$182 times 46$],[462],[1],[4],[6],[41],[355],[7,965],[8,372],
   [$185 times 45$],[477],[0],[2],[10],[45],[339],[7,929],[8,325],
   [$188 times 44$],[411],[0],[1],[13],[39],[309],[7,910],[8,272],
   [$192 times 43$],[453],[0],[1],[8],[44],[341],[7,862],[8,256],
   [$195 times 42$],[423],[0],[1],[10],[43],[303],[7,833],[8,190],
 )]]

== Checking one row

For $195 times 42$ the nonzero depth counts sum to $1+10+43+303+7833=8190=195 dot 42$. The leaves use $81 dot 1+27 dot 10+9 dot 43+3 dot 303+7833=9480$ of the $19,683$ possible words of length nine. The membership check verifies which pair reaches each leaf.

#pagebreak()

= Strategies for 24 to 41 items on one side

The two hidden items stay fixed throughout a replay. At every node the tested subset is determined by the answer history alone. One instruction can therefore serve many different sets of labels.
#align(center)[#block(width:100%)[
 #set text(size:11.6pt)
 #set par(justify:false)
 #table(columns:(1.5fr,1fr,.65fr,.65fr,.65fr,.82fr,1fr,1.1fr,1.1fr), align:center+horizon,
   inset:(x:1.5pt,y:3.05pt), stroke:none,
   fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
   cell[Sizes],cell[Cuts],cell[4],cell[5],cell[6],cell[7],cell[8],cell[9],cell[Total],
   [$199 times 41$],[448],[1],[0],[6],[53],[314],[7,785],[8,159],
   [$203 times 40$],[439],[1],[0],[9],[63],[317],[7,730],[8,120],
   [$206 times 39$],[462],[0],[0],[5],[54],[280],[7,695],[8,034],
   [$210 times 38$],[448],[0],[0],[8],[45],[304],[7,623],[7,980],
   [$214 times 37$],[445],[0],[0],[12],[53],[308],[7,545],[7,918],
   [$219 times 36$],[422],[0],[1],[10],[59],[268],[7,546],[7,884],
   [$223 times 35$],[445],[0],[3],[12],[51],[272],[7,467],[7,805],
   [$228 times 34$],[404],[1],[2],[10],[43],[290],[7,406],[7,752],
   [$233 times 33$],[403],[1],[2],[7],[42],[274],[7,363],[7,689],
   [$238 times 32$],[374],[1],[0],[7],[39],[276],[7,293],[7,616],
   [$243 times 31$],[389],[0],[1],[9],[36],[271],[7,216],[7,533],
   [$248 times 30$],[400],[1],[0],[4],[50],[269],[7,116],[7,440],
   [$254 times 29$],[370],[1],[1],[8],[46],[269],[7,041],[7,366],
   [$260 times 28$],[391],[0],[0],[8],[51],[254],[6,967],[7,280],
   [$265 times 27$],[359],[1],[1],[5],[44],[251],[6,853],[7,155],
   [$272 times 26$],[369],[0],[0],[7],[43],[238],[6,784],[7,072],
   [$279 times 25$],[360],[0],[2],[5],[48],[219],[6,701],[6,975],
   [$285 times 24$],[338],[1],[0],[7],[37],[242],[6,553],[6,840],
 )]]

== Checking one row

For $285 times 24$ the nonzero depth counts sum to $1+7+37+242+6553=6840=285 dot 24$. The leaves use $243 dot 1+27 dot 7+9 dot 37+3 dot 242+6553=8044$ of the $19,683$ possible words of length nine. The membership check verifies which pair reaches each leaf.

#pagebreak()

= Strategies for 10 to 23 items on one side

As the fixed side gets smaller, the larger side can exceed 256. An initial test must then separate its labels into two sets of at most 256, since fixing the defective on the smaller side leaves only binary answers.
#align(center)[#block(width:100%)[
 #set text(size:11.6pt)
 #set par(justify:false)
 #table(columns:(1.5fr,1fr,.65fr,.65fr,.65fr,.82fr,1fr,1.1fr,1.1fr), align:center+horizon,
   inset:(x:1.5pt,y:3.05pt), stroke:none,
   fill:(x,y)=>if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},
   cell[Sizes],cell[Cuts],cell[4],cell[5],cell[6],cell[7],cell[8],cell[9],cell[Total],
   [$293 times 23$],[330],[0],[0],[6],[40],[239],[6,454],[6,739],
   [$300 times 22$],[335],[0],[1],[7],[41],[207],[6,344],[6,600],
   [$308 times 21$],[330],[0],[2],[3],[33],[197],[6,233],[6,468],
   [$317 times 20$],[307],[0],[1],[1],[41],[194],[6,103],[6,340],
   [$325 times 19$],[293],[0],[1],[2],[36],[187],[5,949],[6,175],
   [$332 times 18$],[287],[0],[1],[0],[37],[177],[5,761],[5,976],
   [$342 times 17$],[272],[0],[1],[0],[31],[160],[5,622],[5,814],
   [$351 times 16$],[275],[0],[2],[4],[24],[127],[5,459],[5,616],
   [$361 times 15$],[262],[0],[1],[2],[16],[132],[5,264],[5,415],
   [$372 times 14$],[234],[0],[0],[2],[20],[138],[5,048],[5,208],
   [$384 times 13$],[219],[0],[0],[1],[10],[133],[4,848],[4,992],
   [$394 times 12$],[200],[0],[1],[3],[10],[107],[4,607],[4,728],
   [$406 times 11$],[187],[0],[0],[2],[11],[74],[4,379],[4,466],
   [$419 times 10$],[154],[0],[0],[0],[8],[67],[4,115],[4,190],
 )]]

== The last row

Choose 205 of the 419 labels and 3 of the 10. The pure answers leave $205 times 3$ and $214 times 7$ pairs. The mixed answer leaves $205 times 7+214 times 3=2077$ pairs. The strategy uses 154 instructions at 3,508 internal histories. Its 4,190 terminal histories are distinct.

#pagebreak()

= A necessary test on multisets

Let $S$ be a multiset of rectangles with disjoint vertex sets, and let $|S|$ denote their total area. Its individual components may be transposed. A cut on a component $R=(a,b)$ is a pair of integers $0<=i<=a$, $0<=j<=b$. Write its four contributions as
$ A=(i,j), quad B=(a-i,b-j), $
$ U=(i,b-j), quad V=(a-i,j). $
The three children of $S$ are the multiset of all $A$, the multiset of all $B$, and the multiset of all $U,V$, respectively, omitting zero areas. This describes every test. Conversely, any such list of cuts can be implemented because the components have disjoint vertex sets.

== The test with $k$ queries left

Call a state *admissible* if it passes the following recursion.

1. Require $|S|<=3^k$. Each nonempty rectangle must be within the $k$-test boundary in #link(tablec)[Table C.1] for $1<=k<=8$. At $k=0$ require only $|S|<=1$.
2. Remove all components of area one. Accept if at most one component remains. The proof on page 2 justifies this step.
3. Otherwise require a list of cuts whose three children pass with $k-1$ tests. We will sometimes relax this step by checking fewer children or testing them only against necessary inequalities.

#result[
*Lemma 2.* Every searchable state is admissible. The same is true if one removes any subcollection of its rectangles, rows or columns before applying the test.
]

*Proof.* A ternary search tree of depth $k$ distinguishes at most $3^k$ pairs. Any strategy restricts to a smaller candidate set by using the same queries on the remaining vertices. This proves the individual bounds and justifies deleting unit pairs. In a successful strategy each outcome of the first query has its own successful strategy with one fewer query. Induction gives the claim. $square$

For enumeration we use a sorted list as the key. Complementation of the entire query exchanges the two pure answers. We may therefore fix the order of the two pure contributions of the first rectangle. Their orders on all other rectangles are free.


#pagebreak()

#set text(size:13.4pt)
#set par(leading:.63em,spacing:.86em)

= Charging a cost to each rectangle

A *price* at level $k$ is a nonnegative function $w$ on individual allowed rectangles, with $w(emptyset)=0$, and a cap $C$. It is valid if every searchable multiset $S$ satisfies
$ sum_(R in S) w(R) <= C. $
Area with cap $3^k$ is one price. We use other prices to distinguish states of similar area. The construction develops the weighted histories in #link(prior)[ilpoli’s note 2431521].

== Starting with three queries

There are 18 nonempty allowed rectangles at level three, including the unit. Enumerate all nondecreasing lists of nonunit rectangles of total area at most 27, pruning a prefix only if it fails Lemma 2. Append enough units to reach area 27. There are 5,616 resulting multisets, including the 27 units alone. For any supplied nonnegative costs on the 18 rectangles take the maximum sum over this list as cap. This covers the nonunit part of every searchable state together with at least all its units.

For example, for $a>=b$ the cost $w(a,b)=(a-1)b$ with one extra unit for $4 times 4$ has maximum sum 19 over the list. It immediately excludes the two rectangles $4 times 4$ and $8 times 1$. Their total area is only 24, but their costs sum to 20.

== Combining prices

#result[
*Lemma 3.* Let $(p,C_P)$ and $(m,C_M)$ be valid at level $k-1$. The following gives a valid price at level $k$.
$ w(R) = min_("cuts of " R) (p(A)+p(B)+m(U)+m(V)), $
$ C=2 C_P+C_M. $
The minimum may omit cuts for which any component, or the pair $U,V$ by itself, violates a necessary lower-level condition.
]

*Proof.* Choose any successful strategy. By restriction, the first cut it induces on each component occurs among those in the corresponding minimum. The sum of the minima is at most the charge on those particular cuts. Summing by outcome bounds the latter by $C_P+C_P+C_M$. $square$

The choice of the costs affects the time needed for verification. We chose them by linear optimization on examples of tight states. The proof only uses integer costs, the base enumeration and Lemma 3. Each proposed price receives its own independently calculated cap.


#pagebreak()

= Excluding the next size

Start with each proposed maximum plus one. On the first cut require that all four contributions lie within Table C.1 at level eight and that $|U|+|V|<=6\,561$. For $113 times 80$ this leaves 528 ordered choices, or 264 up to complementation. For each of them ask if the mixed child still has a chance of success.

#result[
*Finite verification.* Apply the following rules at every visited node.

- At eight, apply the price bounds to all three children and recurse only on the mixed child.
- At seven, apply the price bounds to all three children and recurse on the two pure children. Save the mixed states for the six-test check whenever both pure children pass.
- At six through one, require all three children to pass. At zero, use the area test.
]

At levels four through seven, pair consecutive price rows as in Lemma 3. Through level six we may also exclude individual cuts for which $U,V$ by themselves fail. A charge in excess of a cap rules out a child.

For speed the program keeps a vector of accumulated charges. On each remaining rectangle it computes the minimum of each charge separately. It rejects a prefix whenever the partial sum plus these minima exceeds a cap in even one coordinate. Since each completion pays at least these minima, this pruning preserves every successful list. This is also the reason that the code may sort choices by a selected charge and stop scanning when its cap is exceeded.


== Why the order of testing is harmless

Only a restriction or a necessary inequality can cause rejection. The orientation of the cut on the first rectangle can be fixed up to complement, because replacing the whole query by its complement only exchanges answers 0 and 2. For later rectangles both orientations must be considered. The code stores the result for a sorted multiset of rectangles at a specified budget. Relabeling and transposing components do not affect which future outcomes can be realized.

The calculation has one direction. Even a surviving cut would merely leave that instance undecided. To prove existence we instead use the full labeled strategies.

#pagebreak()

= The failed first queries

For each fixed size $m$ we start with the rectangle $(n(9,m)+1) times m$. The second column includes every choice of the two test sizes that passes the eight-test rectangle bounds and the mixed area bound. A star marks rows where the earlier direct calculations used all three children at seven tests. The current grouped verifier considers all three in every row.

#align(center)[#block(width:98%)[
 #set par(justify:false)
 #set text(size:11.1pt)
 #table(columns:(1.4fr,1fr,1fr,.87fr,.22fr,1.4fr,1fr,1fr,.87fr),align:center+horizon,inset:(x:1pt,y:3.7pt),
 fill:(x,y)=>if x==4 {white} else if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},stroke:none,
 cell[Excluded],cell[Cuts],cell[Mixed],cell[Left],[],cell[Excluded],cell[Cuts],cell[Mixed],cell[Left],
 [$99 times 92$],[522],[261],[0],[], [$126 times 71$∗],[530],[265],[0],
 [$100 times 91$],[524],[262],[0],[], [$128 times 70$],[521],[261],[0],
 [$101 times 90$],[528],[264],[0],[], [$130 times 69$],[510],[255],[0],
 [$102 times 89$],[532],[266],[0],[], [$131 times 68$∗],[528],[264],[0],
 [$103 times 88$],[536],[268],[0],[], [$133 times 67$],[520],[260],[0],
 [$104 times 87$],[540],[270],[0],[], [$135 times 66$],[516],[258],[0],
 [$105 times 86$∗],[546],[273],[0],[], [$137 times 65$],[508],[254],[0],
 [$106 times 85$∗],[552],[276],[0],[], [$139 times 64$],[506],[253],[0],
 [$108 times 84$],[527],[264],[0],[], [$140 times 63$∗],[528],[264],[0],
 [$109 times 83$],[532],[266],[0],[], [$142 times 62$∗],[527],[264],[0],
 [$110 times 82$∗],[541],[271],[0],[], [$144 times 61$∗],[524],[262],[0],
 [$112 times 81$],[518],[259],[0],[], [$146 times 60$∗],[527],[264],[0],
 [$113 times 80$],[528],[264],[0],[], [$149 times 59$∗],[504],[252],[0],
 [$114 times 79$∗],[538],[269],[0],[], [$151 times 58$∗],[510],[255],[0],
 [$116 times 78$],[519],[260],[0],[], [$153 times 57$∗],[512],[256],[0],
 [$117 times 77$∗],[528],[264],[0],[], [$156 times 56$∗],[497],[249],[0],
 [$119 times 76$],[512],[256],[0],[], [$158 times 55$∗],[502],[251],[0],
 [$120 times 75$∗],[524],[262],[0],[], [$161 times 54$],[490],[245],[0],
 [$122 times 74$],[511],[256],[0],[], [$163 times 53$∗],[496],[248],[0],
 [$123 times 73$∗],[524],[262],[0],[], [$166 times 52$∗],[487],[244],[0],
 [$125 times 72$],[514],[257],[0],[], [$168 times 51$∗],[496],[248],[0],
 )]]
“Cuts” counts ordered first cuts after the initial filter. “Mixed” counts distinct mixed states at eight tests. “Left” counts surviving cuts. Every first query has an impossible outcome. Restricting to a smaller rectangle excludes every larger width at that shore. The replay tables give the reverse inequalities for these rows.

#pagebreak()

= The failed first queries continued

For each fixed size $m$ we start with the rectangle $(n(9,m)+1) times m$. The second column includes every choice of the two test sizes that passes the eight-test rectangle bounds and the mixed area bound. A star marks rows where the earlier direct calculations used all three children at seven tests. The current grouped verifier considers all three in every row.

#align(center)[#block(width:98%)[
 #set par(justify:false)
 #set text(size:11.1pt)
 #table(columns:(1.4fr,1fr,1fr,.87fr,.22fr,1.4fr,1fr,1fr,.87fr),align:center+horizon,inset:(x:1pt,y:3.7pt),
 fill:(x,y)=>if x==4 {white} else if y==0 {rgb("#e5f0ef")} else if calc.even(y) {rgb("#f3f6fa")},stroke:none,
 cell[Excluded],cell[Cuts],cell[Mixed],cell[Left],[],cell[Excluded],cell[Cuts],cell[Mixed],cell[Left],
 [$171 times 50$∗],[488],[244],[0],[], [$255 times 29$∗],[364],[182],[0],
 [$174 times 49$∗],[480],[240],[0],[], [$261 times 28$∗],[354],[177],[0],
 [$177 times 48$∗],[478],[239],[0],[], [$266 times 27$∗],[356],[178],[0],
 [$180 times 47$∗],[474],[237],[0],[], [$273 times 26$∗],[340],[170],[0],
 [$183 times 46$∗],[474],[237],[0],[], [$280 times 25$∗],[322],[161],[0],
 [$186 times 45$∗],[470],[235],[0],[], [$286 times 24$∗],[325],[163],[0],
 [$189 times 44$∗],[472],[236],[0],[], [$294 times 23$∗],[302],[151],[0],
 [$193 times 43$∗],[456],[228],[0],[], [$301 times 22$∗],[296],[148],[0],
 [$196 times 42$∗],[461],[231],[0],[], [$309 times 21$∗],[280],[140],[0],
 [$200 times 41$∗],[446],[223],[0],[], [$318 times 20$∗],[265],[133],[0],
 [$204 times 40$∗],[437],[219],[0],[], [$326 times 19$∗],[252],[126],[0],
 [$207 times 39$∗],[444],[222],[0],[], [$333 times 18$∗],[260],[130],[0],
 [$211 times 38$∗],[440],[220],[0],[], [$343 times 17$∗],[236],[118],[0],
 [$215 times 37$∗],[436],[218],[0],[], [$352 times 16$∗],[231],[116],[0],
 [$220 times 36$∗],[421],[211],[0],[], [$362 times 15$∗],[212],[106],[0],
 [$224 times 35$∗],[418],[209],[0],[], [$373 times 14$∗],[196],[98],[0],
 [$229 times 34$∗],[408],[204],[0],[], [$385 times 13$∗],[168],[84],[0],
 [$234 times 33$∗],[394],[197],[0],[], [$395 times 12$∗],[164],[82],[0],
 [$239 times 32$∗],[390],[195],[0],[], [$407 times 11$∗],[144],[72],[0],
 [$244 times 31$∗],[382],[191],[0],[], [$420 times 10$∗],[123],[62],[0],
 [$249 times 30$∗],[382],[191],[0],[],[],[],[],[],
 )]]
“Cuts” counts ordered first cuts after the initial filter. “Mixed” counts distinct mixed states at eight tests. “Left” counts surviving cuts. Every first query has an impossible outcome. Restricting to a smaller rectangle excludes every larger width at that shore. The replay tables give the reverse inequalities for these rows.

#pagebreak()

= Checking several six-test lists at once

For the 16 exclusions reported with group counts, the original first pass produces 15,200,512 six-test lists in 6,777,547 groups. The program #raw("grouped.cpp") regenerates all the groups and rules each one out. Additional price tests can reduce these intermediate counts.

== The information retained

Keep all rectangles with both sides larger than one. For the other components, called stars, keep their number $r$ and their total length $S$. As before we may discard isolated edges in a necessary condition. Each star contributes one piece to a pure answer and the complementary piece to mixed. Include pieces of length zero. A cut therefore places $t$ pieces on one pure answer, $r-t$ on the other, and $r$ on mixed. Their lengths sum to $S$. We allow arbitrary lengths with that sum, ignoring which two pieces had a common parent.

== A necessary test

For a fixed cut of the retained rectangles and one orientation, let $A,B,H$ denote their three child lists. Define $U(X,j)$ as the maximum total length of at most $j$ stars which can be added to $X$ at five tests. If $X$ already fails then this orientation fails. Otherwise a necessary condition is
$ U(A,t)+U(B,r-t)+U(H,r) >= S $
for some $0<=t<=r$. Each length is at most 32. Feasibility is downward closed by deletion, so binary search and enumeration of integer partitions suffice. In particular, after finding the two pure maxima it suffices to test the remaining demand on mixed.

== Speeding up the enumeration

For each price and number of pieces, minimize charge over lengths with at least the given total by successively appending a piece of length 0 to 32. This bounds $U$ from above. The sum of both pure charges and the mixed charge cannot exceed the sum of their caps. Minimize separately over each remaining rectangle and over the star pieces for an early rejection. Choose any valid price pair for ordering the cuts. For each assigned rectangle, its excess over its own minimum consumes the corresponding slack.

At five tests apply the same inequality to every prefix of the stars in decreasing order of length. For a fixed cut of the other rectangles every prefix must pass, by deletion. Bound each four-test capacity from above by trying all cuts and applying the sum of three capacities again. At three tests append stars of lengths 0 through 8 using the transition table. Cap totals by the free volume in each child.

#pagebreak()
= The small end of the table

The #link("https://arxiv.org/pdf/2611.09076v2#page=10")[published formulas and small cases] give the first eight values. The ninth is from the #link("https://lefttosolve.com/api/desk/board?problem=arxiv-2609.38489&since=2728443")[earlier nine-row calculation]. Here we check all nine directly. The first cut lists the numbers tested in the larger and smaller populations. The replay files use the same convention as for Theorem 1.

#align(center)[#block(width:100%)[
 #set text(size:12.5pt)
 #table(columns:(1fr,1fr,1.4fr,1.3fr,1.4fr),align:center+horizon,stroke:none,inset:(x:3pt,y:4pt),
 fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},
 cell[$m$],cell[$n(9,m)$],cell[First cut],cell[Instructions],cell[Pairs],
[1],[512],[256 and 0],[9],[512],
[2],[511],[256 and 1],[23],[1,022],
[3],[503],[255 and 1],[36],[1,509],
[4],[496],[253 and 2],[53],[1,984],
[5],[481],[241 and 1],[58],[2,405],
[6],[473],[231 and 2],[80],[2,838],
[7],[457],[227 and 2],[99],[3,199],
[8],[447],[222 and 2],[110],[3,576],
[9],[432],[214 and 3],[145],[3,888],
 )]]

== Checking the short upper bounds from zero tests

For at most nine rows the verifier #raw("shortshore.py") proves upper bounds at budgets $k=0,...,9$ in that order. It tries to exclude width one above each entry. When testing a new entry a single rectangle is compared with the proposed upper table only at a strictly smaller budget that has already been checked. At zero, at most one pair is possible.

In a list, write $(t,d)$ for a block of $t$ rows and $2^k-d$ columns. Fixing one row gives $d>=0$. A query selecting $p$ rows from this block and $2^(k-1)-x$ columns has complementary parts $q=t-p$ and deficit $d-x$. Its children are $(p,x)$ and $(q,d-x)$ on the pure answers, and $(p,d-x),(q,x)$ on mixed. Drop zero row counts. Both $x$ and $d-x$ lie between 0 and $2^(k-1)$, even if the corresponding piece is empty.

#pagebreak()
= Filtering the short searches

For any $j$ stars the sum of their deficits is at least
$ L_j(k)=sum_(i>=0)(j-2^i)_+ binom(k,i). $
At zero this follows by counting pairs. At a test the mixed list retains all $j$ rows and the pure lists partition them. Each star has one child in mixed and one in a pure list, so their two deficits sum to the parent deficit. Induction and convexity in $j$ now give the result since
$ L_j(k)-L_j(k-1)=L_(floor(j/2))(k-1)+L_(ceil(j/2))(k-1). $
This applies to every subset by restriction.

== Charging column pieces

Give each block’s deficit an integer weight $0 <= w <= 2$. At zero, charge the sum of the weights less the largest weight on any block with just one row, taking this largest weight to be zero if none exists. For an all-star list, order weights from largest to smallest. Charge the $j$th weight times $L_j(k)-L_(j-1)(k)$ and sum. The prefix inequalities prove this by summation by parts.

For each row cut divide each piece’s weight into integers among its occurrences. Sum the three child lower bounds and maximize over such divisions. If row choices are unknown take the minimum of these maxima. This recursion is valid by induction. Single blocks may use the earlier upper table. In particular if all weights in a sublist are two, half the charge rounded up is a valid lower bound on the unweighted sum.

== Exhausting the remaining cuts

At each row cut impose the resulting child inequalities on the integer column choices. The code omits some redundant inequalities. For an inequality $sum c_i x_i>=b$, maximize each summand over its current interval. A negative total slack rules out the box. With nonnegative slack $s$, no $x_i$ with $c_i!=0$ can be farther than $floor(s/abs(c_i))$ from its maximizing endpoint. Repeat, then branch over every remaining integer until all columns are fixed. Recur on all three answers. A cut and its complement differ only by exchanging the pure answers. The search excludes every adjacent size.

#pagebreak()
= Checking the earlier table

The exclusions above use the *upper* sides of #link(tablec)[Table C.1]. Here is a short way to prove those bounds as part of the calculation. Run #raw("python3 -B confirm.py --through-eight"). This checks that all three programs contain the same table and uses #raw("early8.cpp") to verify it in order of increasing budget. The positive nine-test strategies already run all the way to individual pairs.

The row at budget $k$ records candidate maxima $a_b$ in order of the smaller side $b=1,dots,l$. The first entry is $2^k$, by fixing one item. At zero tests one pair is the limit. At each subsequent budget rule out $(a_b+1) times b$ for $b=2,dots,l$ and also $(l+1) times (l+1)$. Restriction then settles all larger sizes. In particular, eight tests cannot distinguish $56 times 56$ pairs.

#align(center)[#block(width:94%)[
 #set text(size:12.5pt)
 #table(columns:(1.1fr,1.4fr,1.5fr,1.7fr),align:center+horizon,stroke:none,inset:(x:3pt,y:3pt),
 fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},
 cell[Tests],cell[Last side $l$],cell[Exclusions],cell[First cuts],
 [1],[1],[1],[0],
 [2],[2],[2],[0],
 [3],[4],[4],[2],
 [4],[6],[6],[11],
 [5],[11],[11],[38],
 [6],[19],[19],[162],
 [7],[32],[32],[757],
 [8],[55],[55],[3,788],
 )]]

== What is checked

Count first cuts after the single-rectangle and mixed volume checks, identifying cuts with the same unordered pure and mixed rectangle shapes. Only the mixed answer needs to be excluded. For lists at three tests or fewer use the elementary recursion. At four to six tests use the price and enumeration rules above.

At seven tests, save every mixed list that passes the filters when both pure children pass. A trivial survivor would stop the verification. Check each saved list recursively at six tests, keeping a record of lists already processed. This gives 27,108 distinct six-test lists. All fail. The full run excludes 130 rectangles after examining 4,758 first cuts. At each level the only single-rectangle bounds used for rejection have smaller budgets.


#pagebreak()
= Reproducing the exclusions

The proof uses finite tests of integer inequalities. Prices are supplied to make the enumeration faster. Any proposed prices can be checked by Lemma 3. A proof file need not contain a single failed branch.

== How the two passes fit together

A successful first cut would leave a successful mixed state with eight tests. The test at that state would have to pass the price checks and produce a successful mixed state with seven tests. For such a state we enumerate all component cuts. Whenever the two pure answers pass, we store the mixed state at six tests. If the search ends earlier with an undecided state, the program reports failure. Thus a successful strategy would require some stored state to pass. Repeated states need only one check, since their future feasibility is independent of their history.

For $333 times 18$ the first pass with #raw("--counts") stores 5,662,290 lists in 2,549,547 groups. The default settings lead to 2,371 lists in 2,188 groups. Both start with 260 ordered cuts and 130 distinct mixed answers. The additional price tests remove branches earlier. Both enumerations finish with no surviving group.

== Rounding and screening

Write $D=10^6$. If total cost is at most $C>0$, the sum of the costs scaled by $D/C$ and rounded down is at most $D$. Using a smaller cost or dropping a price is also safe. Add the two pure charges before comparing with twice their common cap. In full precision we may instead use the pure and mixed prices together as in Lemma 3.

For any one inequality, subtract the sum of the individual minima from the cap. The resulting slack bounds the sum of the excess charges. Rounding each excess down to a multiple of a bin size enlarges the allowed set. Minimizing another charge over the remaining choices subject to this rounded bound, one component at a time, gives a valid lower bound. The minimizing choices may differ between inequalities.

== Size of the numbers

A base cost is at most $10^8$. A propagated rectangle cost is at most its area times this bound, since cuts partition the pairs. At level $k$ the cap is at most $3^k dot 10^8$. Scaling through level seven thus uses products at most $3^7 dot 10^14$, within signed 64-bit range. The normalized charges used in the subsequent sums are each at most $D$. Cached entries require equality of the full key.

#pagebreak()
= Reading the entire boundary

For any pair of positive sizes write $a$ for the larger and $b$ for the smaller. The first page gives $w_b$ for $1<=b<=94$. We explain how these finitely many entries answer the question for *every* size, including when the specified side is the larger one.

#result[
*Completion of Theorem 1.* The strategies for $b=1,dots,9$ are in the short table. The main replay tables include all $b=10,dots,94$. Thus each $w_b times b$ is possible. For $b<=9$ use the deficit exclusions. For $10<=b<=92$ use the failed first queries. The checks on page 2 cover the next two exclusions and $95 times 95$. Every remaining case follows by deleting labels or exchanging sides. $square$
]

In particular, the known lower bound of 97 at $b=92$ improves to an equality at 98. Karpelevitch also asked explicitly whether 113 could be reached at $b=80$. The boundary gives 112 there. For $b=18,19$ the entries are 332 and 325. The respective first tests select $(150,7)$ and $(151,7)$.

== Inverting the table

If a specified side $m$ has at most 94 items, its maximum partner is $w_m$. For $m>=95$ take the largest index $b$ with $w_b>=m$. For example, $w_18=332$ and $w_19=325$, so a side of size 330 has maximum partner 18. For $m>512$ no positive partner is possible. The table is strictly decreasing.

There are $sum_(b=1)^94(w_b-b+1)=16,297$ feasible pairs up to exchange. Precisely 94 are squares, so there are $2 dot 16,297 - 94=32,500$ ordered pairs of sizes. Evaluating $b w_b$ gives a unique maximum up to exchange,
$ 92 dot 98=9,016. $

== Using a strategy

The file #raw("boundary.csv") lists the widths and areas. Run #raw("python3 -B solve.py 19 325 --hidden 10 25") to simulate a search. The two label sets now start at 1 independently. To use actual replies, start without the option and rerun with #raw("--answers") followed by the digits received, for example #raw("--answers 120"). The search stops as soon as a unique pair remains.

#pagebreak()
= Optimal first tests in one population

Suppose instead that the two defectives are hidden among $N$ items without a known division. Write $A(k)$ for the largest searchable $N$ in this model. We recover #link(paper+"#page=4")[Karpelevitch’s Theorem 3.1] and classify the possible first divisions of an optimal strategy. The first test divides the items into $x$ outside and $y$ inside, up to complementation, with $x>=y$.

#result[
*Corollary 4.* At $N=192$ an optimal first division is either $112+80$ or $111+81$. Both occur. The following table gives every such division at the maximum for each budget from two to ten tests. Each entry in the last column gives the smaller part $y$.
]

#align(center)[#block(width:84%)[
 #set text(size:12pt)
 #table(columns:(.8fr,1fr,2fr),align:center+horizon,stroke:none,inset:(x:3pt,y:2.5pt),
 fill:(x,y)=>if y==0 {rgb("#d6e9e7")} else if calc.odd(y) {rgb("#f3f6fa")},
 cell[Tests],cell[Maximum],cell[Smaller part],
 [2],[3],[1],
 [3],[5],[2],
 [4],[8],[3, 4],
 [5],[13],[5, 6],
 [6],[22],[9, 10, 11],
 [7],[38],[16, 17, 18, 19],
 [8],[65],[27, 28, 29, 30, 31, 32],
 [9],[112],[47, 48],
 [10],[192],[80, 81],
 )]]

*Proof.* We have $A(0)=A(1)=2$ since a single test on three items cannot distinguish all three pairs. For larger populations an optimal first division is nonempty on both sides. The pure replies require $x,y<=A(k-1)$, with no condition from an impossible reply. The mixed reply requires #K($x$,$y$) in $k-1$ tests. These conditions also suffice by attaching the three strategies separately. Thus one takes the largest $x+y$ subject to these tests or retains the previous maximum.

The 131 earlier rectangle bounds are attained by the cuts in #raw("previous.txt"), checked on 172,848 labeled pairs. Use those bounds through budget eight and Theorem 1 at nine. At the last step $x<=112$ forces $80<=y<=96$ to reach 192. Values 95 and 96 fail the square test. From 80 through 94 only the first two allow the required sum, and neither permits a larger sum. $square$

For $3<=N<=192$, use the least $k$ with $N<=A(k)$. The same criterion gives *4,416* permissible first divisions across these 190 sizes. They are listed in #raw("openings.csv"). For each one, #raw("openings.py") restricts the strategies for pure replies to the relevant labels and uses a boundary rectangle for the mixed reply. We replayed all 34,794,331 hidden pairs counted across these trees, including 18,336 pairs for each 192-item strategy.

#pagebreak()
= Checking the computation

Run the commands in the #raw("frontier") folder with Python 3.9 or later. The full run also needs a C++17 compiler. No optimizer, solver or network connection is required.

== Labeled strategies and tables

#raw("python3 -B confirm.py --quick")

This compares the public notes with the archived texts, checks first-cut counts and replays the positive strategies on labeled inputs. It also checks all earlier rectangle witnesses and the one-population strategies in Corollary 4. This check alone proves the constructive directions. It skips the expensive exclusions.

#raw("python3 -B openings.py --all")

This optional check constructs a strategy for every optimal first division in the one-population table and tests it on every pair. To print the complete tree with 81 of 192 items in the first test use #raw("python3 -B openings.py --show 192 81").

== Full proof

#raw("python3 -B confirm.py --jobs 4")

This adds the short-side proof, the induction through eight tests, the compact constructions and all 86 adjacent or square exclusions. Omit #raw("--jobs 4") to run the exclusions one at a time. For a single entry add #raw("--shore 18") or another specified side. For the original intermediate counts add #raw("--counts").

The five-test and six-test inequalities use #raw("bigger.txt"), #raw("prime6") and #raw("focus.txt"). A file gives a family count and 16 rows of 18 prices per family, in increasing $(a,b)$ order with $a>=b$. All caps are recalculated. The faster first pass adds the first 30 families from the last file to the 28 in the first. At six tests #raw("grouped.cpp") reconstructs the groups from scratch and uses all three files.

== Earlier certificates

The direct verifier in the research notes uses 64 price rows, with 96 additional rows at two sizes. The script can also run this slower check. The compact strategies leave single rectangles and the bottom five tests to a search, with four exceptions giving one more test. The explicit trees use no search and no tables of earlier results.

The underlying problems and earlier bounds are due to Fedor Karpelevitch, #link(paper)[_Certified exact bounds for adaptive quantitative group testing with two defectives_], Theorems 3.1 and 3.2 and §3.3. The eleven-test maximum for a single population is separate.

