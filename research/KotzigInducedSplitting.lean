import research.KotzigInducedPaths

/-! # Five-stage splitting of an induced tree in its original vertex type -/
namespace KotzigInducedSplitting
open Finset SimpleGraph KotzigLeafPeeling KotzigStarStep KotzigTreeSplitting KotzigInducedStages

theorem split {A : Type*} [DecidableEq A] (G : SimpleGraph A) (K U : Finset A)
    (tree : (G.induce (K : Set A)).IsTree) (uk : U ⊆ K)
    (d : ℕ) (large : 16 ≤ d) (order : 4*d^2 ≤ K.card) (marked : K.card ≤ d^3*U.card) :
    ∃ R₁ R₂ R₃ R₄ : Finset A, ∃ b : ℕ,
      R₁ ⊆ R₂ ∧ R₂ ⊆ R₃ ∧ R₃ ⊆ R₄ ∧ R₄ ⊆ K ∧
      d*R₁.card ≤ K.card ∧ K.card ≤ d^6*(U ∩ R₁).card ∧
      AddsStars G d R₁ R₂ ∧ Restores G ∅ (d^8) R₂ R₃ ∧
      d*b ≤ K.card ∧ AddsPaths G b R₃ R₄ ∧ Restores G ∅ (d^8) R₄ K := by
  classical
  let U' : Finset K := univ.filter (fun a => a.val ∈ U)
  have ueq : lift U'=U := by
    ext a
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      exact mem_image.mpr ⟨⟨a,uk h⟩,by simp [U',h],rfl⟩
  have ucard : U'.card=U.card := by rw [← lift_card,ueq]
  obtain ⟨T₁,T₂,T₃,T₄,b,s₁,s₂,s₃,small,marks,star,first,pathCount,path,last⟩ :=
    KotzigTreeSplitting.split (G.induce (K : Set A)) tree U' d large
      (by simpa using order) (by simpa [ucard] using marked)
  have markeq : (U' ∩ T₁).card=(U ∩ lift T₁).card := by
    rw [← lift_card]
    have eq : lift (U' ∩ T₁)=lift U' ∩ lift T₁ := image_inter _ _ Subtype.val_injective
    rw [eq,ueq]
  refine ⟨lift T₁,lift T₂,lift T₃,lift T₄,b,lift_mono s₁,lift_mono s₂,lift_mono s₃,
    lift_subset T₄,?_,?_,KotzigInducedStages.stars G T₁ T₂ d star,?_,?_,
    KotzigInducedStages.paths G T₃ T₄ path,?_⟩
  · simpa using small
  · simpa [markeq] using marks
  · simpa using KotzigInducedStages.restores G first
  · simpa using pathCount
  · simpa [KotzigInducedStages.lift] using KotzigInducedStages.restores G last

end KotzigInducedSplitting
