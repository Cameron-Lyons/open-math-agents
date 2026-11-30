import FormalConjectures.Wikipedia.ResolutionOfSingularities

/-! A proper smooth resolution pulls back to any nonempty open of its target. -/
namespace ResolutionOpen
open AlgebraicGeometry CategoryTheory
universe u

theorem cancel_base_mono {A B S T : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    (j : S ⟶ T) [Mono j] (h : Scheme.BirationalOver (a ≫ j) (b ≫ j)) :
    Scheme.BirationalOver a b := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p, (cancel_mono j).mp ?_⟩
  simpa only [Scheme.PartialIso.IsOver,Category.assoc] using hp

theorem restricted_birational {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    (hu : Dense (U : Set X)) (hv : Dense ((f ⁻¹ᵁ U) : Set Y))
    (hf : Scheme.BirationalOver f (𝟙 X)) :
    Scheme.BirationalOver (f ∣_ U) (𝟙 U.toScheme) := by
  apply cancel_base_mono U.ι
  rw [morphismRestrict_ι,Category.id_comp]
  have up : Scheme.BirationalOver U.ι (𝟙 X) := by
    simpa using U.birationalOver_of_dense (𝟙 X) hu
  exact (((f ⁻¹ᵁ U).birationalOver_of_dense f hv).trans hf).trans up.symm

theorem restrict_resolution {S X : Scheme.{u}} (s : X ⟶ S) (U : X.Opens)
    (hu : (U : Set X).Nonempty) (res : Scheme.HasResolution s) :
    Scheme.HasResolution (U.ι ≫ s) := by
  obtain ⟨Y,f,integral,proper,smooth,bir⟩ := res
  let : IsIntegral Y := integral
  let : IsProper f := proper
  let : Smooth (f ≫ s) := smooth
  have onto := Scheme.surjective_of_birationalOver_id f bir
  let : IrreducibleSpace X := Function.Surjective.irreducibleSpace f.continuous onto
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := onto x
  have hv : ((f ⁻¹ᵁ U) : Set Y).Nonempty := ⟨y,by change f y ∈ U; rw [show f y = x from hy]; exact hx⟩
  let : Nonempty (f ⁻¹ᵁ U).toScheme := ⟨⟨hv.choose,hv.choose_spec⟩⟩
  refine ⟨(f ⁻¹ᵁ U).toScheme,f ∣_ U,isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι,inferInstance,?_,
    restricted_birational f U (U.2.dense ⟨x,hx⟩) ((f ⁻¹ᵁ U).2.dense hv) bir⟩
  rw [←Category.assoc,morphismRestrict_ι,Category.assoc]
  infer_instance

#print axioms cancel_base_mono
#print axioms restrict_resolution
end ResolutionOpen
