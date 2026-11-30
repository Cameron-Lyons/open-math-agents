import research.KotzigPeelingGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The exact leaf-deletion construction in the Case A hypothesis -/
namespace KotzigLeafCore
open Finset SimpleGraph KotzigLeafPeeling

/-- Any requested number of separated leaves can be deleted as a batch
with distinct surviving parents. -/
theorem select {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (S : Finset A) (leaf : ∀ x ∈ S, G.degree x=1)
    (separate : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y ∧ ∀ z, ¬(G.Adj x z ∧ G.Adj y z))
    (m : ℕ) (enough : m ≤ S.card) :
    ∃ Q ⊆ S, Q.card=m ∧ Batch G univ Q := by
  classical
  obtain ⟨Q,qs,card⟩ := exists_subset_card_eq enough
  have existsParent (x : Q) : ∃ y, G.Adj x.val y ∧ ∀ z, G.Adj x.val z → z=y :=
    degree_eq_one_iff_existsUnique_adj.mp (leaf _ (qs x.property))
  choose parent adj unique using existsParent
  have inj : Function.Injective parent := by
    intro x y eq
    by_contra ne
    have different : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    exact (separate _ (qs x.property) _ (qs y.property) different).2 (parent x)
      ⟨adj x,eq ▸ adj y⟩
  have outside (x : Q) : parent x ∉ Q := by
    intro h
    have ne : x.val ≠ parent x := (adj x).ne
    exact (separate _ (qs x.property) _ (qs h) ne).1 (adj x)
  refine ⟨Q,qs,card,subset_univ _,⟨parent,inj⟩,?_,?_⟩
  · intro x; exact mem_sdiff.mpr ⟨mem_univ _,outside x⟩
  · intro x; exact ⟨mem_univ _,mem_univ _,adj x,fun z _ hz => unique x z hz⟩

/-- The residual graph is a tree, with the exact deleted-leaf cardinality
and an injective parent map into the residual vertex set. -/
theorem residual {A : Type*} [Fintype A] [DecidableEq A] (G : SimpleGraph A)
    (tree : G.IsTree) (Q : Finset A) (batch : Batch G univ Q) :
    (G.induce ((univ \ Q : Finset A) : Set A)).IsTree ∧
    (univ \ Q : Finset A).card+Q.card=Fintype.card A ∧
    ∃ parent : Q ↪ (univ \ Q : Finset A), ∀ x : Q, At G univ x.val (parent x).val := by
  have connected : (G.induce (↑(univ : Finset A) : Set A)).Connected := by
    rw [coe_univ]
    exact tree.connected.map (induceUnivIso G).symm.toHom (induceUnivIso G).symm.toEquiv.surjective
  refine ⟨⟨KotzigPeelingGraph.connected batch connected,tree.isAcyclic.induce _⟩,?_,?_⟩
  · simpa using card_sdiff_add_card_eq_card (subset_univ Q)
  · obtain ⟨_,p,inside,leaf⟩ := batch
    exact ⟨⟨fun x => ⟨p x,inside x⟩,fun _ _ h => p.injective (congrArg Subtype.val h)⟩,leaf⟩

end KotzigLeafCore
