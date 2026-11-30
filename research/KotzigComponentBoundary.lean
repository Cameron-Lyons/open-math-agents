import research.KotzigPathComponents

/-! # Counting path components after deleting prescribed tree vertices -/
namespace KotzigComponentBoundary
open Finset SimpleGraph
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]

open Classical in
/-- Each component outside B consumes a distinct incidence at B. -/
theorem component_bound (con : G.Connected) (B : Finset A) (b0 : B.Nonempty) :
    Nat.card (G.induce (↑(univ \ B) : Set A)).ConnectedComponent ≤ ∑ v ∈ B, G.degree v := by
  classical
  let H := G.induce (↑(univ \ B) : Set A)
  let hit (c : H.ConnectedComponent) (x : A) := ∃ h : x ∈ univ \ B, H.connectedComponentMk ⟨x,h⟩=c
  have boundary (c : H.ConnectedComponent) : ∃ b ∈ B, ∃ x, G.Adj b x ∧ hit c x := by
    obtain ⟨s,orig⟩ := c.exists_rep
    obtain ⟨b,mem⟩ := b0
    obtain ⟨w⟩ := con.preconnected b s.val
    have endpt : hit c s.val := ⟨s.property,orig⟩
    have start : ¬hit c b := fun ⟨h,_⟩ => (mem_sdiff.mp h).2 mem
    obtain ⟨z,x,edge,other,inside⟩ := KotzigPathComponents.exists_boundary_edge (S:={x | hit c x}) w endpt start
    refine ⟨z,?_,x,edge,inside⟩
    by_contra out
    have good : z ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _,out⟩
    obtain ⟨hx,id⟩ := inside
    have link : H.Adj ⟨z,good⟩ ⟨x,hx⟩ := edge
    exact other ⟨good,(ConnectedComponent.eq.mpr link.reachable).trans id⟩
  choose b mem x edge part using boundary
  let index (c : H.ConnectedComponent) : Σ v : B, (G.neighborFinset v.val) :=
    ⟨⟨b c,mem c⟩,⟨x c,(G.mem_neighborFinset _ _).mpr (edge c)⟩⟩
  have inj : Function.Injective index := by
    intro i j eq
    have xeq := congrArg (fun z : Σ v : B, (G.neighborFinset v.val) => z.2.val) eq
    change x i=x j at xeq
    obtain ⟨a,id⟩ := part i
    obtain ⟨a',id'⟩ := part j
    exact id.symm.trans (by simpa only [xeq] using id')
  let _ : Fintype H.ConnectedComponent := Fintype.ofSurjective H.connectedComponentMk (fun c => c.exists_rep)
  change Nat.card H.ConnectedComponent ≤ _
  rw [Nat.card_eq_fintype_card]
  have count := Fintype.card_le_of_embedding (⟨index,inj⟩ : H.ConnectedComponent ↪ Σ v : B, (G.neighborFinset v.val))
  rw [Fintype.card_sigma] at count
  simp only [Fintype.card_coe,card_neighborFinset_eq_degree] at count
  exact count.trans_eq (sum_attach B (fun v => G.degree v))

/-- For a tree, excising all exceptional degrees costs at most twice the
number of excised vertices in boundary incidences. -/
theorem incidence_bound (tree : G.IsTree) (B : Finset A) (two : ∀ x ∉ B, G.degree x=2) :
    (∑ v ∈ B, G.degree v) ≤ 2*B.card := by
  classical
  have sum := G.sum_degrees_eq_twice_card_edges
  have e := tree.card_edgeFinset
  have outside : (∑ v ∈ univ \ B, G.degree v) = (univ \ B).card*2 := by
    rw [sum_congr rfl (fun v h => two v (mem_sdiff.mp h).2)]
    simp
  have total := sum_sdiff (f:=fun v => G.degree v) (subset_univ B)
  have count := card_sdiff_add_card_eq_card (subset_univ B)
  rw [outside] at total
  rw [card_univ] at count
  omega

end KotzigComponentBoundary


