import research.KotzigInducedCover
import research.KotzigPrunedBlocks

/-! # Bare paths after large-star pruning
The uncovered-vertex budget charges the protected subtree additively.
All remaining error is controlled by the number of eligible leaf parents. -/
namespace KotzigPrunedCover
open Finset SimpleGraph KotzigLeafPeeling KotzigStarPruning KotzigBarePeeling
variable {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)

theorem cover (tree : G.IsTree) (S K : Finset A) (d m : ℕ)
    (conS : (G.induce (S : Set A)).Connected) (sizeS : 2 < S.card)
    (ks : K ⊆ S) (conK : (G.induce (K : Set A)).Connected)
    (sizeH : 1 < (S \ cut G S K d).card) (m0 : 0 < m) :
    ∃ b, ∃ F : Bare G S m b,
      (∀ z, F.v z ∈ S \ cut G S K d ∧ F.v z ∉ K ∪ hubs G S K d) ∧
      b*m ≤ (S \ cut G S K d).card ∧
      (S \ cut G S K d).card ≤ b*m+K.card+
        (m+1)*(2*d+3)*(centers G S K).card := by
  classical
  let H := S \ cut G S K d
  obtain ⟨_,disjoint,_,_,_,_⟩ := remove G S K d
  have kh : K ⊆ H := fun x hx => mem_sdiff.mpr ⟨ks hx,Finset.disjoint_left.mp disjoint hx⟩
  obtain ⟨conH,leaves⟩ := few_outside G S K d conS sizeS
  have treeH : (G.induce (H : Set A)).IsTree := ⟨conH,tree.isAcyclic.induce _⟩
  obtain ⟨b,F,valid,bound⟩ := KotzigInducedCover.cover G H K (hubs G S K d)
    treeH sizeH kh conK m m0
  have off (z) : (F.v z).val ∉ hubs G S K d :=
    fun h => (valid z).1 (mem_union_right K h)
  let R := KotzigPrunedBlocks.restore G S K d m b F (fun z => (valid z).2) off
  refine ⟨b,R,fun z => ⟨(F.v z).property,(valid z).1⟩,?_,?_⟩
  · have count := Fintype.card_le_of_injective F.v F.v.injective
    simpa using count
  · have hubs : (hubs G S K d).card ≤ (centers G S K).card :=
      card_le_card (filter_subset ..)
    have hubcost := Nat.mul_le_mul_left (m+1) hubs
    have leafcost := Nat.mul_le_mul_left (2*(m+1)) leaves
    change H.card ≤ b*m+K.card+(m+1)*(2*d+3)*(centers G S K).card
    nlinarith

/-- The small core after peeling the bare paths retains the protected
subtree. Restoring stars, leaf matchings, and the middle path pairs is
handled by the existing structural lemmas for the returned bare blocks. -/
theorem core (tree : G.IsTree) (S K : Finset A) (d m : ℕ)
    (conS : (G.induce (S : Set A)).Connected) (sizeS : 2 < S.card)
    (ks : K ⊆ S) (conK : (G.induce (K : Set A)).Connected)
    (sizeH : 1 < (S \ cut G S K d).card) (m2 : 2 ≤ m) :
    ∃ b, ∃ F : Bare G S m b,
      (∀ z, F.v z ∈ S \ cut G S K d ∧ F.v z ∉ K ∪ hubs G S K d) ∧
      b*m ≤ (S \ cut G S K d).card ∧
      K ⊆ active F (m-1) \ cut G S K d ∧
      (active F (m-1) \ cut G S K d).card ≤
        K.card+(m+1)*(2*d+3)*(centers G S K).card+2*b := by
  classical
  obtain ⟨b,F,valid,fit,bound⟩ := cover G tree S K d m conS sizeS ks conK sizeH (by omega)
  obtain ⟨_,disjoint,_,_,_,_⟩ := remove G S K d
  refine ⟨b,F,valid,fit,?_,?_⟩
  · intro x hx
    refine mem_sdiff.mpr ⟨?_,Finset.disjoint_left.mp disjoint hx⟩
    exact KotzigBareBudget.protected_mem F (ks hx)
      (fun z eq => (valid z).2 (eq ▸ mem_union_left _ hx)) (m-1)
  · have small := KotzigPrunedBlocks.small_core G S K d m b F m2 (fun z => (valid z).1)
    omega

end KotzigPrunedCover
