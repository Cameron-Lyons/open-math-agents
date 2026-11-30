import research.KotzigWalkBlocks
import research.KotzigComponentBoundary
import research.KotzigProtectedBoundary

/-! # Almost covering a tree by disjoint bare paths away from prescribed vertices -/
namespace KotzigProtectedBareBlocks
open SimpleGraph Finset KotzigWalkBlocks KotzigComponentBoundary KotzigPathComponents
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]

/-- A connected protected set is charged only its own size. The path
packing cost is proportional to the additional forbidden vertices. -/
theorem cover (tree : G.IsTree) (K B : Finset A) (kb : K ⊆ B)
    (connected : (G.induce (K : Set A)).Connected)
    (two : ∀ v ∉ B, G.degree v=2) (m : ℕ) (m0 : 0 < m) :
    ∃ b, ∃ F : Blocks G m b, (∀ z, F.v z ∉ B ∧ G.degree (F.v z)=2) ∧
      Fintype.card A ≤ b*m+B.card+m*(B \ K).card := by
  classical
  let V := univ \ B
  let H := G.induce (V : Set A)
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
  have count : Fintype.card H.ConnectedComponent ≤ (B \ K).card :=
    KotzigProtectedBoundary.protected_component_bound G tree K B kb connected two
  have total : V.card+B.card=Fintype.card A := by
    simpa [V] using card_sdiff_add_card_eq_card (subset_univ B)
  have cost := Nat.mul_le_mul_right m count
  nlinarith

/-- Almost cover by bare paths avoiding a connected protected subtree
and any further specified vertices. Only leaves outside the protected
subtree enter the path cost. -/
theorem cover_away [Nontrivial A] (tree : G.IsTree) (K Z : Finset A)
    (connected : (G.induce (K : Set A)).Connected) (m : ℕ) (m0 : 0 < m) :
    ∃ b, ∃ F : Blocks G m b,
      (∀ z, F.v z ∉ K ∪ Z ∧ G.degree (F.v z)=2) ∧
      Fintype.card A ≤ b*m+K.card+(m+1)*
        (Z.card+2*((univ \ K).filter (fun v => G.degree v=1)).card) := by
  classical
  let D := (univ \ K).filter (fun v => G.degree v ≠ 2)
  let E := Z ∪ D
  let B := K ∪ E
  have two (v : A) (off : v ∉ B) : G.degree v=2 := by
    by_contra no
    exact off (mem_union_right K (mem_union_right Z
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
        fun h => off (mem_union_left E h)⟩,no⟩)))
  obtain ⟨b,F,valid,bound⟩ := cover G tree K B subset_union_left connected two m m0
  refine ⟨b,F,fun z => ⟨?_,(valid z).2⟩,?_⟩
  · intro h
    rcases mem_union.mp h with h|h
    · exact (valid z).1 (mem_union_left E h)
    · exact (valid z).1 (mem_union_right K (mem_union_left D h))
  · have dcount := KotzigProtectedBoundary.non_two_outside_protected G tree K connected
    have ecount := card_union_le Z D
    have bcount := card_union_le K E
    have remainder : (B \ K).card ≤ E.card := by
      apply card_le_card
      intro v hv
      exact (mem_union.mp (mem_sdiff.mp hv).1).resolve_left (mem_sdiff.mp hv).2
    have cost := Nat.mul_le_mul_left m remainder
    have ecost := Nat.mul_le_mul_left (m+1) ecount
    have dcost := Nat.mul_le_mul_left (m+1) dcount
    change Fintype.card A ≤ b*m+K.card+(m+1)*
      (Z.card+2*((univ \ K).filter (fun v => G.degree v=1)).card)
    change D.card ≤ _ at dcount
    change (m+1)*D.card ≤ _ at dcost
    change E.card ≤ Z.card+D.card at ecount
    change B.card ≤ K.card+E.card at bcount
    nlinarith

end KotzigProtectedBareBlocks


