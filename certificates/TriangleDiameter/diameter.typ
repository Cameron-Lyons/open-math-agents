#import "style.typ": body, result, teal, muted, ink, rule
#let question = "https://mathoverflow.net/questions/376462"
#let board = "https://lefttosolve.com/api/desk/board?problem=mo-376462&since=2775553"
#let previous = "https://lefttosolve.com/api/desk/board?problem=mo-376462&since=2775549"
#let eppstein = "https://arxiv.org/abs/2009.00116"
#let countnote = "https://lefttosolve.com/api/desk/board?problem=mo-376462&since=1950081"
#show: body.with(title:"Few triangle shapes force bounded graph diameter", number:"376462", running:"Triangle shapes and diameter", field:"Discrete geometry", source:question, written:board)
#set text(size:13.7pt)
#set par(leading:.67em,spacing:.90em)
#show math.equation.where(block:true): set block(above:.48em,below:.48em)

= Few triangle shapes force bounded graph diameter

Can convex polyhedra with triangular faces converge to a sphere using only a bounded number of different triangles? The answer is *no*, even when the list may change completely at every stage and the triangles may be arbitrarily thin. We count Euclidean congruence classes, allowing reflection.

#result[
*Theorem 1.* For every positive integer $k$ there is a constant $M(k)$ such that the edge graph of every convex polyhedron with triangular facets of at most $k$ congruence classes has diameter at most $M(k)$.
]

The polyhedra are three-dimensional convex polytopes. Distances in the edge graph count edges. The assertion bounds neither the number of vertices nor their degrees. For example, put apices at equal heights above and below the centre of a regular $m$-gon. The resulting bipyramid has $2m$ congruent faces and graph diameter two.

== Consequence for the sphere

Suppose the boundary has Hausdorff distance at most $epsilon<1$ from the unit sphere. The support function differs from one by at most $epsilon$ in every unit direction. Indeed, maximize the corresponding linear coordinate on each of the two boundaries. A point attaining either maximum has a point of the other boundary within $epsilon$. Intersecting support half-spaces gives containment between the concentric balls of radii $1-epsilon$ and $1+epsilon$. For endpoints $u,v$ of any edge, the midpoint is on the boundary. Hence
$ abs(u-v)^2 = 2 abs(u)^2+2 abs(v)^2-4 abs((u+v)/2)^2
  <= 4(1+epsilon)^2-4(1-epsilon)^2 = 16 epsilon. $
Two vertices extremizing a fixed linear coordinate are at least $2(1-epsilon)$ apart. Every edge has length at most $4 sqrt(epsilon)$, so the graph diameter is at least $(1-epsilon)/(2 sqrt(epsilon))$. Therefore the number of classes tends to infinity in *every* such approximation as $epsilon -> 0$.

This answers the convex formulation of #link(question)[Arthur B’s question] and rules out the additional requirement of uniform vertex distribution there. In particular it applies to convex inscribed polyhedra.

#text(size:10.8pt,fill:muted)[A proposed proof by OpenAI Codex for Cameron-Lyons. #h(1fr) #link(question)[MathOverflow 376462]]

#pagebreak()
= Outline of the proof

We work with Euclidean triangles glued to form a sphere, requiring positive angular defect at every vertex. If diameter can grow, take examples with the fewest possible triangles for the required distance between two marked vertices.

+ *Find a vertex at which to fix the origin.* A positive fraction of all corners belongs to vertices of degree tending to infinity, called hubs. We use a uniformly chosen face to see their neighbourhoods. Cutting out regions between short matching paths bounds the number of ways to see two different hubs at once. In the limiting random map, conditioned on seeing a hub somewhere, almost surely there is exactly one. The hub becomes the origin.
+ *Keep the directions when lengths collapse.* Angles around every other vertex tend to a full turn. Short dual cycles have finite fillings. This lets us consistently place unit edge directions in a plane, including directions of edges whose lengths tend to zero. One fixed linear system then describes all assignments of signed lengths that give vertex positions with these directions.
+ *Choose a scale from altitudes.* Use the largest altitude to a longest side among the visible types. Among the types attaining its order, use the largest diameter. Linear algebra removes much longer length scales without changing the coordinates of the length vector on smaller scales. This prevents a rare but extremely long type from setting the scale for the entire proof.
+ *Sum around vertices and across edges.* In one case signed areas immediately give a contradiction. In the other, the vertex defects give an inequality for a bounded radial function. After subtracting a term which cancels across paired sides, its limiting left side is a positive multiple of area in the two chosen units. The argument needs no integrability assumption on distance to the hub.

== Background

#link(eppstein)[Eppstein] proved bounded diameter for congruent isosceles faces. The counting argument below builds on #link(countnote)[sunidhiashtekar’s note 1950082] about minimum angles. Our #link(previous)[earlier inscribed argument] used a geodesic triangulation of the round sphere. Here all of the geometry after the first page is intrinsic to the glued triangles.

#pagebreak()
= A minimal sphere with two marked points

We prove the stronger intrinsic version. Glue finitely many nondegenerate Euclidean triangles by isometries of paired sides to form a topological sphere. Require each vertex to have positive angular defect, meaning the sum of its incident face angles is strictly less than $2 pi$. We prove Theorem 1 for these gluings. At a vertex of a convex polyhedron the outward normals form a spherical polygon with positive area. Its interior angles are the supplements of the incident face angles, by polarity in each tangent plane. The spherical polygon area formula gives exactly the defect.

Throughout, the triangles are precisely the faces of the map. We allow loops and parallel edges. A triangle can visit the same vertex more than once. Sides and corners are counted with their occurrences. Vertex links are circles. The open edges and open faces are embedded. The dual map is drawn by joining face centres through edge midpoints and has degree three, counted with multiplicity.

Assume for contradiction that the diameter is unbounded. For each positive integer $n$, choose a gluing with two distinct marked vertices $p,q$ at graph distance at least $n$, using at most $k$ triangle types. Choose one with the *least possible number of triangles* among all such marked gluings, including those with loops. Write $F$ for this number, $E$ for the number of edges and $V$ for the number of vertices. In the sequence,
$ 3F=2E, quad V=F/2+2, quad sum_v kappa(v)=4 pi, $
where $kappa(v)$ is the defect. In particular $F$ tends to infinity.

Normalize the maximum edge length to one. Label types, including their three corner positions, once per gluing. Choose an identification of each copy with its type. After passing to a subsequence the list of type labels is fixed. Order the side lengths consistently, fixing all ties along the subsequence. Every angle has a limit. Some sides may shrink to zero. Keep the cyclic orders and the identification of each side with its mate. In particular, two different ends of a loop remain distinguishable.

== Why mark two vertices?

Use the integer function $d(x)$ giving graph distance from $p$. It changes by at most one along each edge. In the cut-and-glue operations below, identified points on the paths have equal values of $d$. The same function on the remaining vertices still gives the lower bound $d(q)-d(p)>=n$ on the distance. Neither marked point is lost.

#pagebreak()
= A positive fraction of corners at large vertices

Let $s(v)$ be the vector counting the labelled corners at $v$, with three entries for each type. Write $theta$ for the vector of the corresponding angles at that stage. Thus $s(v) dot theta<2 pi$. Let $lambda_j$ be the limiting fraction of all faces of type $j$. Pass to a subsequence on which each fraction and each normalized count
$ p_s = lim (1/F) abs({v : s(v)=s}) $
exist. For counts normalized by $F$, Markov’s inequality and $sum_v deg v=3F$ give $sum_s p_s=1/2$. For each corner $i$ of type $j$, taking limits first over any finite set of signatures gives
$ sum_s p_s s_i <= lambda_j. $

*At least one inequality is strict.* Suppose otherwise. Let $Lambda$ repeat $lambda_j$ at the three positions of type $j$. For each $s$ with $p_s>0$ put $x_s=p_s (2 Lambda-s)$. The series of vectors converges absolutely and sums to zero. But
$ x_s dot theta=p_s (2 pi-s dot theta)>0 $
for each fixed such $s$ at all sufficiently late stages. Indeed the signature then occurs, and $Lambda dot theta=pi$ at every stage by the angle sum of a triangle.

Here is why the dependence of the stage on $s$ causes no problem. Restrict the linear functionals $x mapsto x dot theta$ to the span of the $x_s$. They are eventually nonzero by any one fixed signature. Divide each by its norm and take a converging subsequence in the unit sphere of the dual of this finite-dimensional space. The limiting functional is nonnegative on every $x_s$. Since their sum is zero, it vanishes on each. This contradicts norm one.

== Hubs

Choose integers $D_n -> infinity$ slowly enough that the corner frequencies at vertices of degree at most $D_n$ have the limits given by the sums on the left above. This is possible by diagonal selection using each fixed degree cutoff first. Declare vertices of larger degree, as well as $p,q$, to be hubs. The number $N$ of hubs is at most $3F/D_n+2=o(F)$, and a positive fraction of all corners belong to hubs. The fraction of all corners at nonhubs of degree above $D$ tends to zero as $D$ tends to infinity, after taking the upper limit in $n$. Adding $p,q$ costs at most $2D_n$ further low-degree corners, and we choose $D_n=o(F)$.

#pagebreak()
= Two ways to shorten the map

Fix integers $L,D$. Consider paths of at most $L$ edges from a hub to a hub, with all interior vertices nonhubs of degree at most $D$. Take simple paths, including simple loops returning to their initial hub. A loop can consist of just one edge.

Orient the sphere. For a directed path record the sequence of edge types, using a label for each possible edge length. At each internal vertex record all corner labels on each of the two sides in order. Also record $d(x)-d(u)$ along the path, where $u$ is the initial vertex. There are boundedly many such descriptions in terms of $L,D,k$, since the integers lie between $-L$ and $L$.

== Paths between two different hubs

Three internally disjoint paths from $u$ to $v$, identical in description and otherwise disjoint, cannot occur. In the cyclic family some sector between consecutive paths contains neither mark in its interior. The sector is a disk. Delete its interior and identify the matching boundary arcs edge by edge. This gives a sphere again. Equivalently, the retained disk has a pair of equal boundary arcs which are glued together. The edge lengths match.

At every new internal seam vertex the surviving left and right lists of angles together give exactly the old sum at a path vertex. At each endpoint we removed a sector and retained at least one corner. All vertex links are circles and every surviving angular sum is strictly below $2 pi$. Both marks survive, since a hub can occur on a path only at an endpoint. The function $d$ descends as explained earlier. At least one face was deleted, contradicting minimality.

== Nested loops at one hub

Fix a point off the edge graph. For each loop take the closed disk on the side away from this point and direct the loop with its disk on the left. Suppose two loops at $u$ meet only at $u$, their disks are nested, the descriptions agree, and their interiors contain the same subset of the two marks.

Keep the smaller disk and the closed exterior of the larger one. Glue their boundaries in correspondence beginning at $u$. Again this is a sphere. At $u$ the two retained sectors have sum no greater than the original total. At all other seam vertices the matching of left and right lists applies. The marks are preserved, including a possible mark at $u$, and $d$ descends. The open region between the distinct loops contains a face even when they have just one edge each. This also contradicts minimality.

#pagebreak()
= How many short paths can occur?

Constants may depend on $L,D,k$. We claim the following bounds.

+ There are $O(N)$ paths of the specified kind between distinct hubs.
+ There are $O(N+F/M)$ such simple loops at hubs with at least $M$ corners at their base on *each* side between the two edge ends of the loop. Here $M>=1$.

Select a constant fraction of paths with mutually disjoint interiors and no common edge. Greedy selection suffices. Each path has bounded length, and through any internal vertex there are boundedly many choices, branching through degrees at most $D$ and stopping at hubs. Include direct edges and one-edge loops once each.

Between distinct hubs, the selected paths form a planar multigraph. Multiplicity is bounded by the first shortening argument, using a common orientation for each pair. The simple graph has at most $3N$ edges.

== Counting the loops

In the second case the disks away from a common basepoint form a family ordered by containment. Their interiors are disjoint or nested. Indeed their boundaries are disjoint or meet only at a single base vertex. Two Jordan curves meeting at just one point cannot cross there. Form a forest by taking the immediate larger disk as parent whenever it exists.

Leaf disks have disjoint interiors, so there are at most $3F/M$ of them. To see this directly, each contains at least $M$ of the corner sectors at its base in its interior just off that vertex. No sector can be charged to two leaves. The number of branching nodes is less than the leaf count when the forest is nonempty.

Consider a parent with just one child and with base different from the child’s base. Charge the step to the hub at the child. The parent is the smallest disk containing that hub strictly in its interior. Any smaller such disk would lie inside the unique child, which has the hub on its boundary. Since disks containing a given hub strictly are comparable, it is charged at most once.

Thus there are at most $N$ such steps. The remaining chains of single-child steps with constant base have bounded length, by the second shortening argument and the four possible subsets of marks. Cutting at the branching nodes and the charged steps leaves only $O(N+F/M)$ chains. This proves both counts.

#pagebreak()
= Looking from a uniformly chosen face

Choose a uniformly random face of each map. Use the dual graph to measure distance between faces. A ball of any fixed radius contains a bounded number of faces, even at the largest hubs. Record the oriented side pairings, corner labels and hub marks, with all the data needed to read each next step around a vertex. Pass to a subsequence along which all finite rooted neighbourhood probabilities converge. This defines a random rooted map of triangles. Concretely, sample nested finite neighbourhoods with their consistent probabilities. The connected union is the sample.

The following basic properties will be used throughout. A property failing on $o(F)$ faces fails nowhere at finite dual distance from the root in the limit, if the failure is visible within a fixed radius. This follows by counting possible roots within that radius, and then taking a countable union. Rooting can also be done at a uniform corner of the root face. Moving such a corner to the next corner of its vertex link preserves its law. The move permutes all $3F$ corners at each finite stage. In either assertion, convergence on finite neighbourhoods suffices and determines the law on the full sample.

A vertex of the sample means an orbit of corners under the link move. A nonhub orbit is finite almost surely by the tail estimate on nonhub degrees. Every hub orbit is infinite almost surely. Indeed, there are at most $D N=o(F)$ corners at hubs of any fixed bounded degree at most $D$. The root has positive probability to see a hub.

== There is at most one hub orbit

We claim that almost surely, all hub corners in the sample belong to the same link orbit, if there are any. Here are details to account for possible identifications which could be lost in the limit.

Fix a dual radius $r$. Except on a set of arbitrarily small upper probability, the nonhubs seen in that ball have degree at most a fixed $D$. This follows by the tail estimate and the bounded size of a dual ball. Connect two hub corners by following a dual walk through the root, of length at most $2r$. In each triangle walk from the current corner to an end of the next shared side, then cross to the matching corner. At the last face walk to the target corner. This uses at most $2r+1$ edges and at most $2r$ steps in vertex links. Choose actual corners, even when the face visits a vertex twice. At any intermediate nonhub one can turn through the entire link in at most $D$ steps. Every change from a corner to the matching corner at a hub takes one link step.

#pagebreak()
= Following the hub link

Split the walk at hub visits. Between two visits, erase repeated nonhub vertices. The resulting path has bounded length and bounded internal degrees. Its first and last edge ends are preserved. A segment without any edge is just a bounded link walk. If reduction leaves one edge traversed in both directions, the two occurrences at the hub use the same end and are at most one link step apart. Otherwise, for equal hub endpoints, the reduced path is a simple loop. This includes a one-edge loop with two distinct ends.

Write $L$ for a bound on these lengths for the fixed ball. A path between different hubs occurs in only $O(N)$ possibilities by the preceding counts. A loop with at least $M$ corners in each intervening sector occurs in $O(N+F/M)$ possibilities. Each path can affect only a bounded number of root faces, since one of its edges occurs in the given ball. The implied constants are independent of $M$. The other loops can be replaced at the hub by walking around its link for at most $M+2$ steps.

Consequently, outside an event of upper probability at most $O(1/M)$ plus the degree-tail error, any two hub corners in the ball are joined by a bounded number of link steps at a single vertex. The resulting bound depends only on $r,D,M$. This is a finite-neighbourhood assertion. First take the map limit for fixed parameters, then let $M$ grow and the degree-tail error decrease. Finally let $r$ grow through the integers. This proves the claim.

== A simple cycle in the dual

We will also need consistency when walking around a loop of faces. We give directly the counting observation that ensures it. Take a simple cycle of at most $m$ dual edges within $r$ dual steps of a face containing a hub. Call the cycle large on both sides if each open complementary disk contains at least $M$ dual vertices. The number of such cycles is
$ O_(m,r)(N+F/M). $

To prove the bound take a constant fraction of cycles which are pairwise vertex-disjoint. This is possible by bounded degree and bounded cycle length, including loops and cycles of length two. Disjoint circles on a sphere cut it into regions whose adjacency graph is a tree, one edge per circle. A leaf region contains at least $M$ dual vertices, so the tree has at most $F/M$ leaves.

#pagebreak()
= Finite sides and the conditioned law

Mark the regions of the tree containing one or more hubs. There are at most $N$ such regions. Each selected circle is within bounded tree distance of a marked region. Indeed, follow the short dual path to a face incident to a hub and then go to the hub inside that face. After a small perturbation the path crosses at most a bounded number of the disjoint circles, since each dual vertex and edge meets at most one of them. Split the tree at marked nodes and nodes of degree other than two. There are $O(N+F/M)$ pieces, and every unmarked chain between these nodes has bounded length. This finishes the cycle count. The case without any selected circles is immediate.

Condition now on the invariant event that the sample contains a hub. The conditioning has positive probability and moving a uniform corner around a vertex still preserves its law. By the cycle count, every simple dual cycle in this sample bounds a finite side almost surely. Indeed for fixed bounds on the length, distance to the root and distance to a hub, the probability of seeing a cycle large on both sides is $O(1/M)$ in the limit. Whether a side contains at least $M$ vertices is visible by a bounded exploration from the cycle along that side. Every component there is attached to the cycle, and the cyclic orders specify the two sides. If a side has fewer than $M$ vertices, the cycle and that entire side can be recorded in a ball of radius $m+M+2$ about a vertex of the cycle. This finite record has the same disk filling as in the finite maps. It contains no hub in its interior, since the whole link of an interior vertex is accounted for there.

== Vertex sums and reversal of a side

Two observations hold almost surely throughout this conditioned law.

+ Every finite link has limiting angle sum $2 pi$. For fixed $D,delta>0$, at most $4 pi D/delta$ corners in the finite maps are at vertices of degree at most $D$ and defect at least $delta$. This excludes smaller limiting sums. Larger ones violate the original inequalities. At the hub every visible angle tends to zero, since at most $2 pi N/delta=o(F)$ corners at hubs can have angle at least $delta$.
+ Choosing a uniform directed side in the positive boundary order of the root face and moving to the opposite occurrence across it preserves the law of this rooted side. The pairing is an involution on all $3F$ occurrences before the limit. In particular, any bounded quantity changing sign under this move has expected sum zero over the three sides.

These facts about the law use only invariant conditioning. If the hub is not in the root triangle, it is still at finite dual distance from that triangle.

#pagebreak()
= Unit directions and compatible lengths

From now on work in the conditioned sample. Use just those face types of positive root probability. They account for every face almost surely. Indeed a walk that chooses one of the three sides uniformly and crosses it preserves the root law by side reversal. It can reach each face by a finite path of positive probability, so no type of root probability zero can occur anywhere in the sample, almost surely. Their side lengths at stage $n$ are available in the original maps for all sufficiently large $n$. Use one label for each different length, common to all occurrences of that length. We have fixed these labels and all comparisons on our subsequence.

On each triangle direct the boundary positively. Keep the three unit side directions in the limit, choosing one side direction fixed while taking the limit. They are determined up to rotation by the three limiting angles. Directions are recorded even if the lengths tend to zero.

== Consistency

Choose a frame at the root. Carry it across each paired side so the two directed unit vectors are negatives of each other. Write $u_e$ for a resulting unit vector. Around a finite vertex link this rule turns the outgoing rays by the intervening face angles. Their sum is $2 pi$, so the frame returns unchanged.

Every simple cycle of the dual has a finite filling on one side. The cells in it are the dual faces surrounding vertices of finite link. Its boundary walk is a product of conjugates of their boundary walks, since the filled disk is simply connected. This argument applies to a loop or a cycle of two edges as well, using the dual cell structure with multiplicities. Thus the return is trivial around all simple cycles. Erasing immediate reversals and splitting at repeated vertices gives the same conclusion for every closed walk.

#result[
Call an assignment of real numbers $z_e$ to length labels *compatible* if
$ sum_(e in T) z_e u_e=0 $
in each triangle $T$. These are finitely many fixed linear equations. Rotation, reversing the orientation and reflecting a copy preserve the equations. Signed values, including zero, are allowed.
]

#pagebreak()
= Positions with a fixed origin

Compatible numbers define positions of all vertices in a plane with displacements $z_e u_e$ on directed sides. Place one triangle by these differences. Carry the positions across a common edge by matching the two ends. Around each finite link the shared vertex stays fixed. Returning to the first face also restores its directions. A translation fixing one point is trivial, even if all three corners have the same position. The same disk argument proves consistency along all dual walks.

The coordinate is constant on each link orbit, including the hub. Indeed any two corners in the orbit are related by finitely many link steps. Translate the hub to zero. The only remaining freedom is a common rotation. These constructions are measurable. One may give the three corners of the root face an order using their template labels and search outwards to the first hub corner. Any finite list of positions then requires only finite paths. Scalar quantities invariant under a common rotation agree under rerooting. Convergence of compatible vectors implies pointwise convergence of positions with this choice of origin and frame.

== Which triangles set the scale?

For a type $T$ write $D$ for the longest side and $h$ for the altitude to it. Unless a limit is indicated these are positive numbers depending on $n$. Define
$ H = max_T h(T), quad
  L = max_(T: eta(T)>0) D(T), quad
  eta(T)=lim_(n -> infinity) h(T)/H. $
Take subsequences in order, first getting all the $eta(T)$, then taking the ratios to $L$. We may and do take limits in $[0,infinity]$ for all length ratios we use. Since there are finitely many types, at least one has $eta=1$ and $H<=L$. After another subsequence at least one fixed type has $eta>0$ and $D=L$ throughout.

A type with $D/L -> infinity$ necessarily has $h=o(H)$. This will let us control triangles much larger than the ones we are trying to detect. The two cases will be $H/L$ tending to a positive number or to zero.

#pagebreak()
= An estimate for each side direction

Name the vertices so that $A B$ has length $D$, $B C$ is a shortest side of length $b$, and $C A$ has length $c$. Thus $c >= D/2$. This naming need not follow positive boundary order. In formulas using the directed sides $e$ always use positive order.

#block(width:100%,height:107pt,above:4pt,below:4pt)[
  #set text(size:11.5pt)
  #let draw(p,q,col:ink,w:1.1pt) = place(top+left,line(start:p,end:q,stroke:col+w))
  #let tag(p,q,it) = place(top+left,dx:p,dy:q,it)
  #place(top+left,polygon((61pt,25pt),(382pt,25pt),(155pt,86pt),fill:rgb("#eff7f6"),stroke:none))
  #draw((382pt,25pt),(61pt,25pt))
  #draw((61pt,25pt),(155pt,86pt))
  #draw((155pt,86pt),(382pt,25pt))
  #draw((155pt,25pt),(155pt,86pt),col:teal,w:1.35pt)
  #draw((155pt,33pt),(163pt,33pt),col:teal,w:.68pt)
  #draw((163pt,33pt),(163pt,25pt),col:teal,w:.68pt)
  #for v in ((61pt,25pt),(382pt,25pt),(155pt,86pt)) {
    tag(v.at(0) - 2pt,v.at(1) - 2pt,circle(radius:2pt,fill:ink))
  }
  #tag(44pt,21pt,[$B$])
  #tag(389pt,21pt,[$A$])
  #tag(151pt,94pt,[$C$])
  #tag(219pt,8pt,[$D$])
  #tag(94pt,59pt,[$b$])
  #tag(274pt,62pt,[$c$])
  #tag(162pt,47pt,text(fill:teal)[$h$])
  #tag(91pt,31pt,[$beta$])
  #tag(306pt,29pt,[$alpha$])
]

Align the stage-$n$ copy of a triangle with its limiting frame by the direction of the longest side. Let $ell_e$ denote the stage length on $e$. Its actual directed unit vector in this frame is the rotation of $u_e$ by a signed angle $delta_e -> 0$. These comparisons are made one triangle at a time. On the longest side $delta_e=0$.

For a corner $i$ let $w_i$ be its stage angle minus its limiting angle. The exterior turn is $pi$ minus the interior angle, so
$ w_i = delta_"incoming" - delta_"outgoing". $
This identity is exact even at limiting angles zero and $pi$. The two sides agree modulo $2 pi$ and tend to zero.

== The altitude controls the error

Both angles at $A,B$ are acute. Write them as $alpha,beta$. Then $c sin alpha=b sin beta=h$. The direction changes on $C A$ and $B C$ have magnitudes equal to the changes of $alpha$ and $beta$, respectively. Consequently, on each side
$ ell_e abs(delta_e)=O(h). $
Indeed if $h/ell_e -> 0$, the relevant acute angle tends to zero and is at most $(pi/2) h/ell_e$. Otherwise $ell_e=O(h)$ suffices. The constants are uniform over the finite list.

Let $J$ be counterclockwise rotation by $pi/2$. By closure of the actual triangle and the expansion of a rotation we have
$ sum_(e in T) ell_e u_e + sum_(e in T) ell_e delta_e J u_e = o(H). $
The error is bounded by a constant times $sum_e ell_e delta_e^2=o(H)$. In particular the first sum is $O(h)$ by the elementary chord bound for rotation.

#pagebreak()
= Two linear operations on the lengths

The length list $ell$ may fail the compatibility equations. We correct it and then reduce its largest entries. Both steps are finite-dimensional.

== First correct all the equations

If $H/L -> 0$, augment the compatibility system by the equations $z_e=0$ on every label with $ell_e=O(H)$. At $ell$ the residual of this fixed system is $O(H)$ by the side estimate. Hence there is a solution $z$ with
$ z = ell + O(H). $
In fact for any fixed linear map $A$ between finite-dimensional spaces, choose a linear right inverse $B$ on its image. Then $x-B A x$ is in its kernel and the change is bounded in norm by a constant times the norm of $A x$.

If $H/L$ has positive limit, use only the compatibility equations. For types with $D=O(L)$ the residual is $o(L)$ by convergence of the directions. On larger types it is $O(h)=o(H)=o(L)$. Hence in this case take $z=ell+o(L)$.

== Then reduce the large entries

In either case restrict the solution space to the list of coordinates with $ell_e=O(L)$. More precisely, take the linear map from that space to those coordinates. A fixed linear right inverse on its image applied to the restriction of $z$ gives a solution $Z$ with
$ Z = O(L), quad Z_e=z_e " if " ell_e=O(L). $
Extract a subsequence so that $Z/L -> y$. Write $X_n$ for the positions furnished by $Z/L$ and $X$ for those furnished by $y$. Thus $X_n -> X$ pointwise. The increments along each edge are uniformly bounded, though positions themselves may be unbounded.

#result[
The two operations serve different purposes. The small correction $ell-z$ will be used on *all* labels. Only $Z$ is used to construct the varying positions. No estimate of order $H$ for $ell-Z$ on the largest labels is needed.
]

#pagebreak()
= A bounded radial test

We use the same algebraic test in both cases. For $R>=1$ and $x,y in RR^2$ put
$ r(x)=R^2/(R^2+abs(x)^2), quad f_R (x)=(r(x) abs(x)^2)/2, $
$ G_R (x,y)=r(x)r(y) (x+y)/2. $
Vertical bars denote Euclidean norm. The scalar test $f_R$ lies in $[0,R^2/2]$ and vanishes at zero. The vector test is symmetric, equals zero at $(0,0)$ and tends to the midpoint as $R -> infinity$. The useful identity is
$ f_R (y)-f_R (x)=(y-x) dot G_R (x,y). $
Indeed both sides reduce to $r(x)r(y)(abs(y)^2-abs(x)^2)/2$. This holds even for a segment of zero length.

== Uniform bounds

We have $r(x)<=1$ and $r(x) abs(x) <= R/2$ by $2R abs(x) <= R^2+abs(x)^2$. Hence $abs(G_R (x,y))<=R/2$. Also
$ abs(r(x)-r(y)) <= (r(x)r(y))/R^2 (abs(x)+abs(y)) abs(x-y)
  <= abs(x-y)/R. $
Subtracting $G_R (x,x)$ from $G_R (x,y)$ now gives the bound
$ (r(x)r(y))/2 abs(y-x)+r(x) abs(x) abs(r(y)-r(x)) <= abs(x-y). $

For an edge $e=i j$ write $G_e=G_R (X_i,X_j)$ and $m_e=(X_i+X_j)/2$. If bounded vectors $v_e$ independent of $R$ sum to zero on each triangle, then
$ sum_(e in T) v_e dot G_e $
is bounded uniformly in $R$ and the sample. Subtract one common $G_e$ inside the sum. Any two sides share a corner, so their tests differ by at most twice the triangle’s diameter in the positions $X$, which is uniformly bounded. In expectation we may therefore replace $G_e$ by $m_e$ in the limit by dominated convergence. No individual unbounded midpoint is integrated.

#pagebreak()
= The case of positive limiting aspect ratio

Assume first that $H/L$ has a positive limit. Use the positions $X$ from the compatible lengths $y$. Every positively ordered root triangle has nonnegative signed area in these positions.

To check this, consider first a type with $D=O(L)$. All its numbers $y_e$ are the limits of $ell_e/L$ by the improved estimate for $z$. Thus the positions give a limit of positively oriented triangles to this scale, up to translation. The signed area is the limit of $D h/(2 L^2)$. At the type with $D=L$ and $eta>0$ this limit is strictly positive.

For $D/L -> infinity$ one has $h=o(L)$. If $b=o(L)$ then $y$ on the shortest side is zero and the area vanishes. Otherwise $h/b -> 0$ and $h/c -> 0$, so both acute angles at $A,B$ tend to zero. All limiting side directions are parallel to a common line. Even the signed lengths from the second linear operation give zero area.

== Cancellation

Since $y_e u_e$ is the increment on a directed edge and $G_e$ is symmetric in the ends, side reversal gives
$ bb(E) sum_(e in T) y_e J u_e dot G_e=0. $
The summands are bounded for fixed $R$. Compatibility lets us remove the cutoff as on the preceding page. But for each edge $e=i j$,
$ y_e J u_e dot m_e =
  J(X_j-X_i) dot (X_i+X_j)/2 = -det(X_i,X_j), $
using $J x dot y=det(x,y)$. The sum is minus twice the signed area. Its expectation is strictly negative, a contradiction.

It remains to handle $H/L -> 0$. In this case the positions on the chosen scale can all be collinear on each face. We will use the first-order change in directions to recover a nonzero area.

#pagebreak()
= The case of vanishing aspect ratio

Put $epsilon=H/L -> 0$ for the remainder of the proof. Recall that $delta_e$ is a direction change measured within one triangle. The side estimate and the first linear operation allow us to take limits
$ t_e=lim (ell_e delta_e)/H, quad
  lambda_e=lim (ell_e-z_e)/H. $
This takes just one further subsequence. There are finitely many labels and finitely many oriented template sides. The value $lambda_e$ is shared across a paired side. Each $t_e$ belongs to an occurrence of a side in its particular triangle.

Subtract $sum_e z_e u_e=0$ from the expanded closure equation. Dividing by $H$ and applying $-J$ gives
#result[
$ V_e=t_e u_e - lambda_e J u_e,
  quad sum_(e in T) V_e=0. $
]

The $lambda_e$ term will allow us to remove the radial cutoff. We next show how the $t_e$ term arises from the angular defects.

== Two estimates including the largest labels

For every edge occurrence,
$ delta_e Z_e/H -> t_e. $
Indeed for $ell_e=O(L)$ one has $Z_e=ell_e+O(H)$, and $delta_e -> 0$. For $ell_e/L -> infinity$ the type has $h=o(H)$, so $ell_e delta_e=o(H)$, while $Z_e=O(L)$. In particular the displayed products are uniformly bounded.

Further, if $y_e!=0$, then $ell_e/L$ has a positive or infinite limit, and
$ delta_e/epsilon=O(1), quad (delta_e/epsilon)y_e -> t_e. $
For the first assertion use $ell_e abs(delta_e)=O(H)$, and for the second use $Z_e/L -> y_e$. When $y_e=0$, the quotient $delta_e/epsilon$ need not be bounded. This is why we kept the varying positions.

#pagebreak()
= The sign coming from vertex links

A finite link is specified for angle sums by a signature $s$ counting its labelled corners. At a uniformly chosen corner let $s$ denote its vertex signature if its link is finite and let $d_s$ be its degree. Put
$ I_i=bold(1)_{X_i != 0} $
at each corner. In particular $I=0$ at the hub. Use the fixed finite measure on signatures given by
$ nu_s=(bb(P)("finite link of signature " s, X!=0))/d_s. $
The total $sum_s nu_s d_s$ is at most one. For every supported signature, the stage defect
$ kappa_s (n)=2 pi-s dot theta(n)=-s dot w $
is positive for all sufficiently large $n$ depending on $s$. Here $theta(n)$ is the vector of all labelled angles. The equality holds since the limiting link sum is $2 pi$. Although $X!=0$ may be a global event, a given signature with $nu_s>0$ has positive probability without this restriction as well. Its occurrence at the root corner is visible within $d_s$ steps and so occurs at every sufficiently late stage.

== A signed mean bound

The law of a uniform corner is invariant under a link step. For each finite degree, average over all steps of that link. The indicator $I$ stays constant and the angle changes sum to $-kappa_s (n)$. Thus
$ -3 sum_s nu_s kappa_s (n)/epsilon =
  bb(E) sum_(i in T) w_i I_i /epsilon. $
The factor three converts the uniform corner to a sum over the face. These sums are integrable at each fixed stage, since $sum_s nu_s d_s<=1$.

The last sum over a triangle is
$ sum_(e=i j) (delta_e/epsilon)(I_j-I_i). $
This summation by parts uses the incoming minus outgoing identity. A difference of indicators requires $y_e!=0$. Hence each nonzero term is uniformly bounded by the side estimates. In particular the signed means of $kappa_s (n)/epsilon$ under $nu$ are bounded.

#pagebreak()
= Controlling all degrees at once

Write $q_n (s)=kappa_s (n)/epsilon$. We need to handle a possible lack of uniformity in the stage at which each signature has positive defect.

#result[
The functions $q_n$ have bounded norms in $L^1(nu)$, and
$ sum_s nu_s max(-q_n (s),0) -> 0. $
]

Indeed they belong to the finite-dimensional span of the signature coordinates. Each coordinate is integrable because it is bounded by $d_s$. On the support of $nu$, convergence in this space implies convergence at each point, since each point has positive mass.

If the norms were unbounded, pass to a subsequence with norms tending to infinity. Divide by the norms and take a further subsequence converging in that finite-dimensional space. The limit is nonnegative at every supported signature by eventual positivity. Its mean is zero by the signed mean bound. This contradicts norm one. With bounded norms, every convergent subsequence has a nonnegative limit, so the negative parts tend to zero in norm. If $nu$ vanishes the conclusions hold directly.

== Testing by a bounded function

Fix $R$. At every corner set
$ P_i (n) = I_i f_R (X_(n,i)), $
using $X_(n,i)$ for the stage-$n$ compatible position at that vertex. The cutoff $I_i$ depends on the *limiting* position. We have $0<=P_i (n)<=I_i R^2/2$. The quantity is constant around a link, even though it is not determined by its signature alone.

Average as before around the links, now keeping this bounded factor. On a link with $X!=0$ the average is $-q_n (s)P_i (n)/d_s$. Thus
$ bb(E) sum_(i in T) (w_i/epsilon) P_i (n)
  <= (3 R^2)/2 sum_s nu_s max(-q_n (s),0). $
In particular the upper limit of the left side is nonpositive.

#pagebreak()
= Recovering the directional term

Sum by parts once more on the root triangle. The expression inside the last expectation is
$ sum_(e=i j) (delta_e/epsilon) (P_j (n)-P_i (n)). $
For each edge occurrence the term is bounded uniformly in $n$ and the sample for fixed $R$, and converges to $t_e u_e dot G_e$.

+ If $y_e!=0$, the prefactor is bounded and $P_i (n) -> f_R (X_i)$ at both ends, since $f_R (0)=0$. Use $f_R (X_j)-f_R (X_i)=y_e u_e dot G_e$ and $(delta_e/epsilon)y_e -> t_e$.
+ If $y_e=0$, the two limiting positions coincide. If they are zero, both indicators vanish and $G_e=G_R (0,0)=0$. Otherwise both indicators are one. The radial test identity applied to the varying positions gives the term exactly as
  $ ((delta_e Z_e)/H) u_e dot G_R (X_(n,i),X_(n,j)). $
  Here the scalar factor is bounded and tends to $t_e$. By continuity the vector factor tends to $G_e$ even though the limiting segment is a point.

Dominated convergence and the link bound therefore give
$ bb(E) sum_(e in T) t_e u_e dot G_e <= 0. $
Side reversal gives $bb(E) sum_(e in T) lambda_e J u_e dot G_e=0$ for fixed $R$. The two occurrences use the same length label and the endpoints in opposite order. Subtract this zero and recall that the vectors $V_e$ sum to zero on each triangle. We can now remove the radial cutoff.

#result[
$ bb(E) sum_(e in T) V_e dot m_e <= 0. $
All limiting operations so far have used bounded quantities or differences bounded uniformly on a triangle.
]

#pagebreak()
= Evaluating the midpoint sum

Because the vectors $V_e$ sum to zero we may translate all three positions in this calculation. Put $X_B=0$. We claim the contribution of a type to the last inequality is
$ cases(
  0 & "if " D/L -> 0 " or " D/L -> infinity,
  a eta/2 & "if " D/L -> a in (0,infinity).
) $

When $D/L -> 0$ all three positions agree. When $D/L -> infinity$, all $t_e$ vanish by $h=o(H)$. On such a large triangle, if $b=O(H)$ then $y$ vanishes on $B C$ by construction, so $X_C=X_B=0$. The midpoint for that edge is zero. On the other two sides the midpoint is parallel to the side direction. If $b/H -> infinity$ then $h/b -> 0$ and all directions are parallel to one line. In either case each $J u_e dot m_e=0$.

== The types on the chosen scale

Let $D/L -> a in (0,infinity)$ and $b/L -> r$. Because $h/L -> 0$, these are ordinary limits of triangles scaled by $L$ with $B$ at zero. We have
$ X_A=a u, quad X_B=0, quad X_C=r u, $
where $u$ is the unit direction from $B$ to $A$. Indeed $beta$ tends to zero if $r>0$, and $r=0$ gives $X_C=0$ directly. Also $c/L -> a-r >= a/2$. On each noncollapsed side the midpoint is parallel to the direction. The only possibly collapsed side is $B C$, of midpoint zero in that case. Thus the $lambda_e$ terms again contribute zero.

#block(width:100%,height:86pt,above:6pt,below:7pt)[
  #set text(size:11.4pt)
  #let spot(x,y,item) = place(top+left,dx:x,dy:y,item)
  #let stroke(p,q,col,w) = place(top+left,line(start:p,end:q,stroke:col+w))
  #stroke((48pt,37pt),(392pt,37pt),ink,1pt)
  #for x in (48pt,160pt,392pt) {
    spot(x - 2.45pt,34.55pt,circle(radius:2.45pt,fill:ink))
  }
  #for ((x,m,u),c) in (((104pt,46pt,[$m_(B C)$]),rgb("#924f2f")),((276pt,46pt,[$m_(C A)$]),teal)) {
    stroke((x,33pt),(x,42pt),c,1.5pt)
    spot(x - 12pt,m,text(fill:c,u))
  }
  #spot(35pt,15pt,[$B=0$])
  #spot(145pt,15pt,[$C=r u$])
  #spot(374pt,15pt,[$A=a u$])
  #spot(75pt,65pt,text(fill:rgb("#924f2f"))[$t_(B C)=-eta$])
  #spot(248pt,65pt,text(fill:teal)[$t_(C A)=eta$])
]
#align(center,text(size:10.9pt,fill:muted)[The two midpoints when $r>0$, with $B$ translated to the origin.])

Suppose the positive order is $A,B,C$. The direction change on $A B$ is zero. The angle $alpha$ at $A$ tends to zero, and $delta_(C A)=alpha$ by the incoming minus outgoing rule. Hence
$ t_(C A) = lim (c alpha)/H = lim h/H = eta, quad u_(C A)=u. $

#pagebreak()
= A positive contribution

The side $C A$ contributes $eta(a+r)/2$. If $r>0$ then $beta -> 0$, so $delta_(B C)=-beta$ and $t_(B C)=-eta$ by $b sin beta=h$. Since $u_(B C)=u$, the contribution is $-eta r/2$. For $r=0$ the midpoint is zero and the same contribution formula holds. The total is
$ eta(a+r)/2 - eta r/2 = a eta/2. $
If the positive order is reversed, the incoming and outgoing roles switch. Thus the signs of both direction changes just used switch, and so do those of the directed unit vectors. Their products and the midpoint sum are unchanged. This proves the claim for every type.

#result[
All contributions are nonnegative. At least one type of positive root probability has $D=L$ and $eta>0$. The expectation is therefore strictly positive, contradicting the link inequality. This proves Theorem 1. #h(1fr) $square$
]

== What is bounded

The proof gives existence of $M(k)$ without an explicit rate. It works with arbitrary changes in the triangle list, arbitrary side ratios, and arbitrary vertex degrees. It uses strict positivity of every defect in the finite spheres. In particular, the facets in the convex application are actual triangular facets. A subdivision adding vertices of zero defect is outside the intrinsic theorem.

There is an equivalent formulation using the number of different edge lengths. At most $k$ triangle types give at most $3k$ lengths. Conversely, a list of $m$ lengths permits at most $binom(m+2,3)$ triangle types by side-side-side congruence. Thus even the number of distinct edge lengths tends to infinity in convex triangular approximations of the sphere.

#text(size:11.3pt, fill:muted)[#link(question)[Original question] #h(10pt) #link(eppstein)[Eppstein, On Polyhedral Realization with Isosceles Triangles] \
#link(countnote)[Earlier corner-count argument] #h(10pt) #link(previous)[Earlier inscribed case]]

#pagebreak()
= Verification and scope

== From the graph to boundary chains

For the formal reduction we use a consequence of Theorem 1. Between any two points of the boundary one can take a chain of at most $M(k)+2$ segments lying in the boundary. Each point lies on a facet. Join it to one vertex of that facet and use a graph path for the middle part. Repeating the endpoint pads the chain to a common length. The argument only uses membership of the ends and midpoint of every segment in the boundary.

In particular this supplies the hypothesis called #text(size:11pt, raw("ChainBound")) in the accompanying Lean file. The reduction there restates the convex question from #link("https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-376462.lean")[the statement by max-otc]. Lean shows that a boundary sufficiently close to the sphere cannot have this chain bound. The geometric bound proved in the paper is its input.

== What Lean checks

The written proof stands independently. Six Lean files verify particular parts. Their inputs are identified so the remaining geometric and probabilistic arguments can be checked separately.

#let lineitem(p, name, desc) = grid(columns:(51pt,116pt,1fr),column-gutter:6pt,
  text(size:11pt,fill:muted,p),text(size:10.8pt,weight:"semibold",raw(name)),text(size:11.8pt,desc))
#block(above:5pt,below:6pt)[
  #lineitem("p. 4","CornerMass","A summable zero-sum family cannot eventually be strictly positive term by term under linear functionals in finite dimension.")
  #lineitem("p. 13","LinearScales","Both linear operations with constants independent of the input lengths.")
  #lineitem("pp. 14–19","RadialTest","Test bounds, the side limit including collapsed sides, and the expectation contradiction once the integral inequalities hold.")
  #lineitem("pp. 17–18","LinkAverages","The negative part tends to zero in mean. Use the weighted signatures in their linear span.")
  #lineitem("pp. 15–21","SideEquations","Summation by parts, signs, closure, and the midpoint identities in real coordinates.")
  #lineitem("pp. 1, 22","BoundaryChains","The chain bound implies the negation of the stated existence claim.")
]

The construction of the random map, the disk arguments, and the geometric passage to the limiting configurations are written mathematics. The supplements do not constitute a formal proof of Theorem 1.
