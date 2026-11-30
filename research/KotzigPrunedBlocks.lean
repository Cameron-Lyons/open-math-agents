import research.KotzigStarPruning
import research.KotzigBareBudget

/-! # Restoring pruned stars around bare paths
Bare blocks in the pruned tree remain bare after the deleted stars are
restored, provided the blocks avoid their centres. The star leaves and
centres survive every bare-path cutoff. -/
namespace KotzigPrunedBlocks
open Finset SimpleGraph KotzigStarPruning KotzigBarePeeling KotzigLeafPeeling
open KotzigWalkBlocks
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

theorem neighbor_stays (S keep : Finset A) (d : ℕ) {x y : A}
    (off : x ∉ hubs G S keep d) (ys : y ∈ S) (edge : G.Adj x y)
    (xs : x ∈ S) : y ∈ S \ cut G S keep d := by
  classical
  refine mem_sdiff.mpr ⟨ys,?_⟩
  intro out
  obtain ⟨v,hv,arm⟩ := mem_biUnion.mp out
  have leaf : At G S y v := (mem_filter.mp arm).2.2
  have same : x=v := leaf.2.2.2 x xs edge.symm
  exact off (same ▸ hv)

noncomputable def restore (S keep : Finset A) (d m b : ℕ)
    (F : Blocks (G.induce (↑(S \ cut G S keep d) : Set A)) m b)
    [DecidableRel (G.induce (↑(S \ cut G S keep d) : Set A)).Adj]
    (two : ∀ z, (G.induce (↑(S \ cut G S keep d) : Set A)).degree (F.v z)=2)
    (off : ∀ z, (F.v z).val ∉ hubs G S keep d) : Bare G S m b :=
  KotzigBareBudget.lift sdiff_subset F two (fun z y ys edge =>
    neighbor_stays G S keep d (off z) ys edge (mem_sdiff.mp (F.v z).property).1)

/-- All original pruned stars survive, with their original parents and
leaf sets, in every cutoff of blocks avoiding their centres. -/
theorem stars_survive (S keep : Finset A) (d m b k : ℕ) (F : Bare G S m b)
    (inside : ∀ z, F.v z ∈ S \ cut G S keep d)
    (off : ∀ z, F.v z ∉ hubs G S keep d) :
    let Q := cut G S keep d
    let B := hubs G S keep d
    let R := active F k
    Q ⊆ R ∧ B ⊆ R \ Q ∧
      (∀ v ∈ B, d ≤ (arms G S keep v).card) ∧
      ∃ parent : Q → (R \ Q : Finset A),
        (∀ x, (parent x).val ∈ B) ∧ ∀ x, At G R x.val (parent x).val := by
  classical
  let Q := cut G S keep d
  let B := hubs G S keep d
  let R := active F k
  obtain ⟨qs,_,bs,large,_,parent,pb,pa⟩ := remove G S keep d
  have qstay : Q ⊆ R := by
    intro x hx
    exact KotzigBareBudget.protected_mem F (qs hx)
      (fun z eq => (mem_sdiff.mp (inside z)).2 (eq ▸ hx)) k
  have bstay : B ⊆ R \ Q := by
    intro x hx
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp (bs hx)).2⟩
    exact KotzigBareBudget.protected_mem F (mem_sdiff.mp (bs hx)).1
      (fun z eq => off z (eq ▸ hx)) k
  refine ⟨qstay,bstay,large,fun x => ⟨(parent x).val,bstay (pb x)⟩,pb,?_⟩
  intro x
  refine ⟨qstay x.property,(mem_sdiff.mp (bstay (pb x))).1,(pa x).2.2.1,?_⟩
  intro y hy edge
  exact (pa x).2.2.2 y (mem_filter.mp hy).1 edge

/-- Removing the surviving star leaves from a cutoff gives precisely
the part of that cutoff in the pruned tree, so the existing core bound applies. -/
theorem small_core (S keep : Finset A) (d m b : ℕ) (F : Bare G S m b)
    (hm : 2 ≤ m) (inside : ∀ z, F.v z ∈ S \ cut G S keep d) :
    (active F (m-1) \ cut G S keep d).card ≤
      (S \ cut G S keep d).card-b*m+2*b := by
  classical
  have same : active F (m-1) \ cut G S keep d =
      (S \ cut G S keep d) ∩ active F (m-1) := by
    ext x
    constructor
    · intro h
      exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,
        (mem_sdiff.mp h).2⟩,(mem_sdiff.mp h).1⟩
    · intro h
      exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (mem_inter.mp h).1).2⟩
  rw [same]
  exact KotzigBareBudget.small_core F hm inside

end KotzigPrunedBlocks
