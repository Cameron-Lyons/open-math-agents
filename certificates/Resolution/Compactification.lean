import OpenResolution

/-! Restrict a resolution from any ambient scheme along an open immersion,
as in a compactification. -/
namespace ResolutionOpen
open AlgebraicGeometry CategoryTheory
universe u

theorem of_source_iso {S X X' : Scheme.{u}} (s : X ⟶ S) (e : X' ≅ X)
    (res : Scheme.HasResolution s) : Scheme.HasResolution (e.hom ≫ s) := by
  obtain ⟨Y,f,int,prop,sm,bir⟩ := res
  letI : IsProper f := prop
  refine ⟨Y,f ≫ e.inv,int,inferInstance,by simpa using sm,?_⟩
  apply cancel_base_mono e.hom
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.id_comp]
  have eb : Scheme.BirationalOver e.hom (𝟙 X) :=
    e.hom.birationalOver (𝟙 X) e.hom (by simp)
  exact bir.trans eb.symm

theorem open_immersion {S X U : Scheme.{u}} (s : X ⟶ S) (j : U ⟶ X)
    [IsOpenImmersion j] [Nonempty U] (res : Scheme.HasResolution s) :
    Scheme.HasResolution (j ≫ s) := by
  have nonempty : (j.opensRange : Set X).Nonempty :=
    ⟨_, Set.mem_range_self (Classical.arbitrary U)⟩
  have restricted := restrict_resolution s j.opensRange nonempty res
  simpa only [←Category.assoc,Scheme.Hom.isoOpensRange_hom_ι] using
    of_source_iso (j.opensRange.ι ≫ s) j.isoOpensRange restricted

#print axioms open_immersion
end ResolutionOpen
