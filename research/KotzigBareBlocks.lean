import research.KotzigWalkBlocks
import research.KotzigComponentBoundary

/-! # Almost covering a tree by disjoint bare paths away from prescribed vertices -/
namespace KotzigBareBlocks
open SimpleGraph Finset KotzigWalkBlocks KotzigComponentBoundary KotzigPathComponents
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Every vertex represented by a block has degree exactly two in the
original tree, even at block endpoints. Removing a forbidden set B costs
at most (2m+1)|B| uncovered vertices. -/
theorem cover (tree : G.IsTree) (B : Finset A) (b0 : B.Nonempty) (two : ∀ v ∉ B, G.degree v=2)
    (m : ℕ) (m0 : 0 < m) :
    ∃ b, ∃ F : Blocks G m b, (∀ z, F.v z ∉ B ∧ G.degree (F.v z)=2) ∧
      Fintype.card A ≤ b*m+(2*m+1)*B.card := by
  classical
  let V := univ \ B
  let H := G.induce (V : Set A)
  let _ : Fintype H.ConnectedComponent := Fintype.ofSurjective H.connectedComponentMk (fun c => c.exists_rep)
  have deg (v : V) : H.degree v ≤ 2 := by
    rw [← two v (mem_sdiff.mp v.property).2,← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx; exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hx)
    · intro a _ b _ e; exact Subtype.ext e
  choose L nd chain within length using (fun c => exists_component_path H (tree.isAcyclic.induce _) deg c)
  obtain ⟨b,F,_,bound⟩ := blocks L nd chain (fun i j a hi hj => (within i a hi).symm.trans (within j a hj)) m m0
  let output : Blocks G m b := ⟨F.v.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i s t e => F.chain i s t e⟩
  refine ⟨b,output,fun z => ⟨(mem_sdiff.mp (F.v z).property).2,two _ (mem_sdiff.mp (F.v z).property).2⟩,?_⟩
  have sum : (∑ c, (L c).length)=V.card := by
    simp_rw [length]
    have eq := card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=H.connectedComponentMk) (fun _ _ => mem_univ _)
    simpa using eq.symm
  rw [sum] at bound
  have count : Fintype.card H.ConnectedComponent ≤ 2*B.card := by
    rw [← Nat.card_eq_fintype_card]
    exact (component_bound G tree.connected B b0).trans (incidence_bound G tree B two)
  have total : V.card+B.card=Fintype.card A := by
    simpa [V] using card_sdiff_add_card_eq_card (subset_univ B)
  have cost := Nat.mul_le_mul_right m count
  nlinarith

end KotzigBareBlocks


