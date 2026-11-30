import research.KotzigBarePeeling

/-! # Sizes and neighbourhoods at the bare-path stage of tree splitting -/
namespace KotzigBareBudget
open Finset SimpleGraph KotzigBarePeeling KotzigWalkBlocks
variable {A : Type*} [DecidableEq A] {m b : ℕ} {G : SimpleGraph A} {S H : Finset A}

/-- Turn degree-two blocks in a residual tree into bare blocks in the
larger ambient forest. Any restored stars attach outside the blocks. -/
def lift (hs : H ⊆ S) (F : Blocks (G.induce (H : Set A)) m b)
    [DecidableRel (G.induce (H : Set A)).Adj]
    (two : ∀ z, (G.induce (H : Set A)).degree (F.v z)=2)
    (clean : ∀ z x, x ∈ S → G.Adj (F.v z).val x → x ∈ H) : Bare G S m b := by
  classical
  let K := G.induce (H : Set A)
  refine ⟨⟨F.v.trans ⟨Subtype.val,Subtype.val_injective⟩,fun i a c e => F.chain i a c e⟩,
    fun z => hs (F.v z).property,?_⟩
  intro i a j c aj jc x xs edge
  have ca : a ≠ c := by intro eq; have := congrArg Fin.val eq; omega
  have ne : F.v (i,a) ≠ F.v (i,c) := fun e => ca (congrArg Prod.snd (F.v.injective e))
  have seteq : {F.v (i,a),F.v (i,c)}=K.neighborFinset (F.v (i,j)) := by
    apply eq_of_subset_of_card_le
    · apply insert_subset_iff.mpr
      exact ⟨(K.mem_neighborFinset _ _).mpr (F.chain i a j aj).symm,singleton_subset_iff.mpr ((K.mem_neighborFinset _ _).mpr (F.chain i j c jc))⟩
    · rw [card_neighborFinset_eq_degree,two,card_insert_of_notMem (by simpa using ne),card_singleton]
  let y : H := ⟨x,clean (i,j) x xs edge⟩
  have mem : y ∈ K.neighborFinset (F.v (i,j)) := (K.mem_neighborFinset _ _).mpr edge
  rw [← seteq,mem_insert,mem_singleton] at mem
  exact mem.imp (congrArg Subtype.val) (congrArg Subtype.val)

theorem protected_mem (F : Bare G S m b) {x : A} (xs : x ∈ S) (off : ∀ z, F.v z ≠ x) (k : ℕ) :
    x ∈ active F k := by classical exact mem_filter.mpr ⟨xs,fun _ _ e => (off _ e).elim⟩

/-- Keeping only the two ends costs two vertices per block, plus all
vertices not covered by a block. The count is on the original ambient type. -/
theorem small_core (F : Bare G S m b) (hm : 2 ≤ m) (inside : ∀ z, F.v z ∈ H) :
    (H ∩ active F (m-1)).card ≤ H.card-b*m+2*b := by
  classical
  let all := univ.image F.v
  let first : Fin m := ⟨0,by omega⟩
  let last : Fin m := ⟨m-1,by omega⟩
  have contained : all ⊆ H := by intro x mem; obtain ⟨z,_,rfl⟩ := mem_image.mp mem; exact inside z
  have allsize : all.card=b*m := by simp [all,card_image_of_injective _ F.v.injective]
  let C j := column F j
  have count j : (C j).card ≤ b := by simpa [C,column] using (card_image_le (s:=(univ : Finset (Fin b))) (f:=fun i => F.v (i,j)))
  have sub : H ∩ active F (m-1) ⊆ (H \ all) ∪ (C first ∪ C last) := by
    intro x mem; obtain ⟨xh,xs⟩ := mem_inter.mp mem
    by_cases h : x ∈ all
    · obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp h
      rcases (at_vertex F _ _ _).mp xs with eq|le
      · obtain rfl : t=first := Fin.ext eq
        exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      · obtain rfl : t=last := Fin.ext (by dsimp [last]; omega)
        exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xh,h⟩)
  have left := (card_le_card sub).trans (card_union_le ..)
  have right := card_union_le (C first) (C last)
  rw [card_sdiff_of_subset contained,allsize] at left
  have lo := count first
  have hi := count last
  omega

end KotzigBareBudget


